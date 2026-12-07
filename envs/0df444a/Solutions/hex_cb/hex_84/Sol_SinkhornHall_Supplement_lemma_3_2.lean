-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:03:28.968245+00:00
-- url     : https://prove2.me/submissions/1b22c8a6-5f24-4e4a-a579-9949a5f1c522

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 3.2.**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 3.2, p.12: "(1) Each submatrix A[I_κ, J_κ] is
approximately (r_κ/R_κ, c_κ/C_κ)-scalable. (2) It holds R_1/C_1 < R_2/C_2 < ⋯ < R_θ/C_θ."

Setting of §2 and §3 (pp.4–5, p.8, p.10): `A` is a nonnegative `n × m` matrix with neither zero
rows nor zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not
assumed. `S` is the family of stable sets of `G(A)`.
`X_0 ⊔ Y_0, …, X_θ ⊔ Y_θ` are the extreme stable sets ordered as on p.12
(`[n] = X_0 ⊃ ⋯ ⊃ X_θ = ∅`, `∅ = Y_0 ⊂ ⋯ ⊂ Y_θ = [m]`), `I_κ = X_{κ−1} \ X_κ`,
`J_κ = Y_κ \ Y_{κ−1}` (3.6), `r_κ`, `c_κ` the restrictions of `r`, `c`, `R_κ = r(I_κ)`,
`C_κ = c(J_κ)`.

**Formalization Note.** The ordered family is an `ExtremeChain`; the statement holds for every
such enumeration (Lemma 3.1 makes it unique). `k : Fin θ` stands for `κ = k + 1`. The submatrix
`A[I_κ, J_κ]` is indexed by the subtypes of `I_κ` and `J_κ`; approximate scalability is the base
`ApproxScalable` (`ℓ₁` marginal error below every `ε > 0` for some positive scaling). -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (ch : ExtremeChain A r c) :
    (∀ k : Fin ch.θ, SinkhornHall.ApproxScalable
        (fun (i : {i // i ∈ ch.I k}) (j : {j // j ∈ ch.J k}) => A i j)
        (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k)) ∧
    StrictMono (fun k : Fin ch.θ => ch.Rk k / ch.Ck k) := by
      have scal : ∀ (I : Type u_1) (J : Type u_2) [Fintype I] [Fintype J] (B : I → J → ℝ)
          (p : I → ℝ) (q : J → ℝ),
          (∀ i j, 0 ≤ B i j) → (∀ i, 0 < p i) → (∀ j, 0 < q j) → ∑ i, p i = 1 → ∑ j, q j = 1 →
          (∀ j, ∃ i, 0 < B i j) →
          (∀ X : Finset I, ∑ i ∈ X, p i ≤
            ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ X, 0 < B i j), q j) →
          SinkhornHall.ApproxScalable (fun i j => B i j) p q := by
        intro I J _ _ B p q hB hp hq hp1 hq1 hcolB hall
        classical
        have hrowB : ∀ i, ∃ j, 0 < B i j := by
          intro i
          by_contra h
          push_neg at h
          have := hall {i}
          have he : Finset.univ.filter (fun j => ∃ i' ∈ ({i} : Finset I), 0 < B i' j) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
              exists_eq_left, Finset.notMem_empty, iff_false, not_lt]; exact h j
          rw [he] at this; simp at this; linarith [hp i]
        have comb : ∀ N : ℕ, ∀ u : I → ℝ, ∀ w : J → ℝ, (Finset.univ.image u).card ≤ N →
            (∀ i j, 0 < B i j → u i ≤ w j) → ∑ i, p i * u i ≤ ∑ j, q j * w j := by
          intro N
          induction N with
          | zero =>
            intro u w hN _
            have h0 : (Finset.univ.image u) = ∅ := Finset.card_eq_zero.mp (by omega)
            have hI : (Finset.univ : Finset I) = ∅ := by simpa using h0
            rw [hI] at hp1; simp at hp1
          | succ N ih =>
            intro u w hN huw
            have hne : (Finset.univ.image u).Nonempty := by
              rw [Finset.image_nonempty]; by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hp1; simp at hp1
            set a := (Finset.univ.image u).max' hne with ha
            have hua : ∀ i, u i ≤ a := fun i =>
              Finset.le_max' _ _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
            by_cases hall_eq : ∀ i, u i = a
            · have h2 : ∀ j, a ≤ w j := fun j => by
                obtain ⟨i, hi⟩ := hcolB j; have := huw i j hi; rw [hall_eq i] at this; exact this
              calc ∑ i, p i * u i = ∑ i, p i * a := by simp_rw [hall_eq]
                _ = ∑ j, q j * a := by rw [← Finset.sum_mul, ← Finset.sum_mul, hp1, hq1]
                _ ≤ ∑ j, q j * w j :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 j) (hq j).le
            · push_neg at hall_eq
              obtain ⟨i0, hi0⟩ := hall_eq
              have hne2 : ((Finset.univ.filter (fun i => u i ≠ a)).image u).Nonempty :=
                ⟨u i0, Finset.mem_image_of_mem u (by simp [hi0])⟩
              set b := ((Finset.univ.filter (fun i => u i ≠ a)).image u).max' hne2 with hb
              have hub : ∀ i, u i ≠ a → u i ≤ b := fun i hi =>
                Finset.le_max' _ _ (Finset.mem_image_of_mem u (by simp [hi]))
              have hbmem : b ∈ (Finset.univ.filter (fun i => u i ≠ a)).image u := Finset.max'_mem _ _
              obtain ⟨ib, hib1, hib2⟩ := Finset.mem_image.mp hbmem
              have hib1' : u ib ≠ a := (Finset.mem_filter.mp hib1).2
              have hba : b < a := by
                rw [← hib2]; exact lt_of_le_of_ne (hua ib) hib1'
              set X := Finset.univ.filter (fun i => u i = a) with hX
              set G := Finset.univ.filter (fun j => ∃ i ∈ X, 0 < B i j) with hG
              set u' : I → ℝ := fun i => if u i = a then b else u i with hu'
              set w' : J → ℝ := fun j => if j ∈ G then w j - (a - b) else w j with hw'
              have hcard : (Finset.univ.image u').card ≤ N := by
                have hsub : Finset.univ.image u' ⊆ (Finset.univ.image u).erase a := by
                  intro v hv
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
                  simp only [u']
                  split_ifs with h
                  · exact Finset.mem_erase.mpr ⟨hba.ne,
                      hib2 ▸ Finset.mem_image_of_mem u (Finset.mem_univ ib)⟩
                  · exact Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.max'_mem _ hne)] at this
                omega
              have huw' : ∀ i j, 0 < B i j → u' i ≤ w' j := by
                intro i j hij
                simp only [u', w']
                by_cases hj : j ∈ G
                · rw [if_pos hj]
                  obtain ⟨i1, hi1, hi1B⟩ := (Finset.mem_filter.mp hj).2
                  have : a ≤ w j := by
                    have := huw i1 j hi1B; rw [(Finset.mem_filter.mp hi1).2] at this; exact this
                  split_ifs with h
                  · linarith
                  · linarith [hub i h]
                · rw [if_neg hj]
                  have hi : u i ≠ a := by
                    intro h; apply hj
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by simp [X, h], hij⟩
                  rw [if_neg hi]; exact huw i j hij
              have key := ih u' w' hcard huw'
              have e1 : ∑ i, p i * u i = ∑ i, p i * u' i + (a - b) * ∑ i ∈ X, p i := by
                rw [Finset.mul_sum, hX, Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [u']
                split_ifs with h
                · rw [h]; ring
                · ring
              have e2 : ∑ j, q j * w j = ∑ j, q j * w' j + (a - b) * ∑ j ∈ G, q j := by
                rw [Finset.mul_sum, hG, Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases h : ∃ i ∈ X, 0 < B i j
                · have hjG : j ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  simp only [w', if_pos hjG, if_pos h]; ring
                · have hjG : j ∉ G := fun hh => h (Finset.mem_filter.mp hh).2
                  simp only [w', if_neg hjG, if_neg h]; ring
              have hXG := hall X
              rw [e1, e2]
              have : (a - b) * ∑ i ∈ X, p i ≤ (a - b) * ∑ j ∈ G, q j :=
                mul_le_mul_of_nonneg_left hXG (by linarith)
              linarith
        have hIne : Nonempty I := by
          by_contra h; rw [not_nonempty_iff] at h; simp at hp1
        set D : (I → ℝ) → J → ℝ := fun u j => ∑ i, B i j * Real.exp (u i) with hDdef
        have hD : ∀ u j, 0 < D u j := by
          intro u j; obtain ⟨i, hi⟩ := hcolB j
          exact lt_of_lt_of_le (mul_pos hi (Real.exp_pos _))
            (Finset.single_le_sum (f := fun i => B i j * Real.exp (u i))
              (fun i _ => mul_nonneg (hB i j) (Real.exp_pos _).le) (Finset.mem_univ i))
        set y : (I → ℝ) → J → ℝ := fun u j => q j / D u j with hydef
        have hy : ∀ u j, 0 < y u j := fun u j => div_pos (hq j) (hD u j)
        set ρ : (I → ℝ) → I → ℝ := fun u i => ∑ j, B i j * Real.exp (u i) * y u j with hρdef
        have hρ : ∀ u i, 0 < ρ u i := by
          intro u i; obtain ⟨j, hj⟩ := hrowB i
          exact lt_of_lt_of_le (mul_pos (mul_pos hj (Real.exp_pos _)) (hy u j))
            (Finset.single_le_sum (f := fun j => B i j * Real.exp (u i) * y u j)
              (fun j _ => mul_nonneg (mul_nonneg (hB i j) (Real.exp_pos _).le) (hy u j).le)
              (Finset.mem_univ j))
        have hcolsum : ∀ u j, ∑ i, B i j * Real.exp (u i) * y u j = q j := by
          intro u j; rw [← Finset.sum_mul]
          show D u j * (q j / D u j) = q j
          field_simp [(hD u j).ne']
        have hρsum : ∀ u, ∑ i, ρ u i = 1 := by
          intro u; simp only [ρ]; rw [Finset.sum_comm]; simp_rw [hcolsum]; exact hq1
        set Ψ : (I → ℝ) → ℝ := fun u => ∑ j, q j * Real.log (D u j) - ∑ i, p i * u i with hΨdef
        set T : (I → ℝ) → I → ℝ := fun u i => u i + Real.log (p i / ρ u i) with hTdef
        have hdec : ∀ u, Ψ (T u) ≤ Ψ u - ∑ i, p i * Real.log (p i / ρ u i) := by
          intro u
          have hDT : ∀ j, D (T u) j = ∑ i, B i j * Real.exp (u i) * (p i / ρ u i) := by
            intro j; simp only [D, T]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.exp_add, Real.exp_log (div_pos (hp i) (hρ u i))]; ring
          have hlog : ∀ j, q j * Real.log (D (T u) j) ≤
              q j * Real.log (D u j) + (y u j * D (T u) j - q j) := by
            intro j
            have h1 := Real.log_le_sub_one_of_pos (div_pos (hD (T u) j) (hD u j))
            rw [Real.log_div (hD (T u) j).ne' (hD u j).ne'] at h1
            have h2 : q j * (D (T u) j / D u j - 1) = y u j * D (T u) j - q j := by
              simp only [y]; field_simp [(hD u j).ne']
            have := mul_le_mul_of_nonneg_left h1 (hq j).le
            rw [h2] at this; linarith
          have hsum : ∑ j, y u j * D (T u) j = 1 := by
            simp_rw [hDT, Finset.mul_sum]
            rw [Finset.sum_comm]
            rw [← hp1]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : ∑ j, y u j * (B i j * Real.exp (u i) * (p i / ρ u i)) =
                (p i / ρ u i) * ρ u i := by
              simp only [ρ]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_; ring
            rw [this]; field_simp [(hρ u i).ne']
          have hA := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlog j
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, hq1] at hA
          have hB2 : ∑ i, p i * T u i = ∑ i, p i * u i + ∑ i, p i * Real.log (p i / ρ u i) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            simp only [T]; ring
          simp only [Ψ]; rw [hB2]; linarith
        have hKL : ∀ u, (∑ i, |ρ u i - p i|) ^ 2 ≤
            4 * (Fintype.card I : ℝ) * ∑ i, p i * Real.log (p i / ρ u i) := by
          intro u
          have hp_le : ∀ i, p i ≤ 1 := fun i => by
            rw [← hp1]; exact Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ i)
          have hρ_le : ∀ i, ρ u i ≤ 1 := fun i => by
            rw [← hρsum u]; exact Finset.single_le_sum (fun i _ => (hρ u i).le) (Finset.mem_univ i)
          have hterm : ∀ i, (Real.sqrt (p i) - Real.sqrt (ρ u i)) ^ 2 ≤
              p i * Real.log (p i / ρ u i) - p i + ρ u i := by
            intro i
            set s := Real.sqrt (p i) with hs
            set t := Real.sqrt (ρ u i) with ht
            have hs0 : 0 < s := Real.sqrt_pos.mpr (hp i)
            have ht0 : 0 < t := Real.sqrt_pos.mpr (hρ u i)
            have hps : p i = s ^ 2 := (Real.sq_sqrt (hp i).le).symm
            have hρt : ρ u i = t ^ 2 := (Real.sq_sqrt (hρ u i).le).symm
            have hl : Real.log (p i / ρ u i) = 2 * Real.log (s / t) := by
              rw [hps, hρt, ← div_pow, Real.log_pow]; norm_num
            have hl2 := Real.one_sub_inv_le_log_of_pos (div_pos hs0 ht0)
            rw [inv_div] at hl2
            rw [hl, hps, hρt]
            have : s ^ 2 * (1 - t / s) = s ^ 2 - s * t := by field_simp
            nlinarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg s)]
          have hH : ∑ i, (Real.sqrt (p i) - Real.sqrt (ρ u i)) ^ 2 ≤
              ∑ i, p i * Real.log (p i / ρ u i) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hρsum u] at this
            linarith
          have habs : ∀ i, |ρ u i - p i| ≤ 2 * |Real.sqrt (p i) - Real.sqrt (ρ u i)| := by
            intro i
            have hs1 : Real.sqrt (p i) ≤ 1 := Real.sqrt_le_one.mpr (hp_le i)
            have ht1 : Real.sqrt (ρ u i) ≤ 1 := Real.sqrt_le_one.mpr (hρ_le i)
            have hfac : ρ u i - p i = (Real.sqrt (ρ u i) - Real.sqrt (p i)) *
                (Real.sqrt (ρ u i) + Real.sqrt (p i)) := by
              have := Real.sq_sqrt (hp i).le; have := Real.sq_sqrt (hρ u i).le; nlinarith
            rw [hfac, abs_mul, abs_sub_comm]
            have : |Real.sqrt (ρ u i) + Real.sqrt (p i)| ≤ 2 := by
              rw [abs_le]; constructor <;>
                nlinarith [Real.sqrt_nonneg (ρ u i), Real.sqrt_nonneg (p i)]
            nlinarith [abs_nonneg (Real.sqrt (p i) - Real.sqrt (ρ u i))]
          have h1 : ∑ i, |ρ u i - p i| ≤ 2 * ∑ i, |Real.sqrt (p i) - Real.sqrt (ρ u i)| := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => habs i
          have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I))
            (f := fun i => |Real.sqrt (p i) - Real.sqrt (ρ u i)|)
          simp only [sq_abs, Finset.card_univ] at h2
          have h0 : 0 ≤ ∑ i, |ρ u i - p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          have h3 : (∑ i, |ρ u i - p i|) ^ 2 ≤ (2 * ∑ i, |Real.sqrt (p i) - Real.sqrt (ρ u i)|) ^ 2 :=
            pow_le_pow_left₀ h0 h1 2
          have hc : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hH hc]
        have hbdd : ∃ L, ∀ u, L ≤ Ψ u := by
          refine ⟨-∑ i, ∑ j, |Real.log (B i j)|, fun u => ?_⟩
          have hmax : ∀ j, ∃ i, 0 < B i j ∧ ∀ i', 0 < B i' j → u i' ≤ u i := by
            intro j
            obtain ⟨i, hi, hmx⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => 0 < B i j)) u
              (by obtain ⟨i, hi⟩ := hcolB j; exact ⟨i, by simp [hi]⟩)
            exact ⟨i, (Finset.mem_filter.mp hi).2, fun i' hi' => hmx i' (by simp [hi'])⟩
          choose istar histar hmaxstar using hmax
          have hc := comb _ u (fun j => u (istar j)) le_rfl (fun i j hij => hmaxstar j i hij)
          set K := ∑ i, ∑ j, |Real.log (B i j)| with hK
          have hlogD : ∀ j, -K + u (istar j) ≤ Real.log (D u j) := by
            intro j
            have h1 : B (istar j) j * Real.exp (u (istar j)) ≤ D u j :=
              Finset.single_le_sum (f := fun i => B i j * Real.exp (u i))
                (fun i _ => mul_nonneg (hB i j) (Real.exp_pos _).le) (Finset.mem_univ _)
            have h2 := Real.log_le_log (mul_pos (histar j) (Real.exp_pos _)) h1
            rw [Real.log_mul (histar j).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
            have h3 : |Real.log (B (istar j) j)| ≤ K := by
              have a1 : |Real.log (B (istar j) j)| ≤ ∑ j', |Real.log (B (istar j) j')| :=
                Finset.single_le_sum (f := fun j' => |Real.log (B (istar j) j')|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
              have a2 : ∑ j', |Real.log (B (istar j) j')| ≤ K :=
                Finset.single_le_sum (f := fun i => ∑ j', |Real.log (B i j')|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
              linarith
            have := neg_abs_le (Real.log (B (istar j) j))
            linarith
          have h4 : ∑ j, q j * (-K + u (istar j)) ≤ ∑ j, q j * Real.log (D u j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlogD j) (hq j).le
          have h5 : ∑ j, q j * (-K + u (istar j)) = -K + ∑ j, q j * u (istar j) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1]; ring
          simp only [Ψ]; linarith
        intro ε hε
        have hex : ∃ u, ∑ i, |ρ u i - p i| < ε := by
          by_contra hcon
          push_neg at hcon
          obtain ⟨L, hL⟩ := hbdd
          have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
          set δ := ε ^ 2 / (4 * (Fintype.card I : ℝ)) with hδ
          have hδ0 : 0 < δ := by positivity
          have hstep : ∀ u, Ψ (T u) ≤ Ψ u - δ := by
            intro u
            have h1 := hKL u
            have h2 : ε ^ 2 ≤ (∑ i, |ρ u i - p i|) ^ 2 := pow_le_pow_left₀ hε.le (hcon u) 2
            have h3 : δ ≤ ∑ i, p i * Real.log (p i / ρ u i) := by
              rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
            linarith [hdec u]
          have hiter : ∀ n : ℕ, Ψ (T^[n] 0) ≤ Ψ 0 - n * δ := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Function.iterate_succ_apply']
              have := hstep (T^[n] 0); push_cast; linarith
          obtain ⟨n, hn⟩ := exists_nat_gt ((Ψ 0 - L) / δ)
          have h1 := hiter n
          have h2 := hL (T^[n] 0)
          rw [div_lt_iff₀ hδ0] at hn
          linarith
        obtain ⟨u, hu⟩ := hex
        refine ⟨fun i => Real.exp (u i), y u, fun i => Real.exp_pos _, hy u, ?_⟩
        have e1 : ∀ i, ∑ j, B i j * Real.exp (u i) * y u j = ρ u i := fun i => rfl
        simp only [e1, hcolsum, sub_self, abs_zero, Finset.sum_const_zero, add_zero]
        exact hu
      classical
      set S := SinkhornHall.Supplement.convS A r c with hS
      have hconvS : Convex ℝ S := convex_convexHull ℝ _
      have hspS : ∀ (X : Finset ι) (Y : Finset κ), SinkhornHall.IsStable A X Y →
          ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) ∈ S :=
        fun X Y h => subset_convexHull ℝ _ ⟨X, Y, h, rfl⟩
      -- helper: a "middle" point below a chord is not extreme
      have H : ∀ L U M : ℝ × ℝ, L ∈ S → U ∈ S → ((M.1, 0) : ℝ × ℝ) ∈ S → U.1 < M.1 → M.1 < L.1 →
          0 < M.2 → ∀ α β : ℝ, 0 < α → 0 < β → α * M.1 + β * M.2 ≤ α * L.1 + β * L.2 →
          α * M.1 + β * M.2 ≤ α * U.1 + β * U.2 → M ∉ S.extremePoints ℝ := by
        intro L U M hL hU hM0 hUM hML hM2 α β hα hβ h1 h2 hext
        rw [mem_extremePoints] at hext
        obtain ⟨hM, hext⟩ := hext
        set s := (L.1 - M.1) / (L.1 - U.1) with hs
        have hLU : 0 < L.1 - U.1 := by linarith
        have hs0 : 0 < s := div_pos (by linarith) hLU
        have hs1 : s < 1 := by rw [hs, div_lt_one hLU]; linarith
        set N : ℝ × ℝ := (1 - s) • L + s • U with hN
        have hNS : N ∈ S := hconvS hL hU (by linarith) hs0.le (by ring)
        have hN1 : N.1 = M.1 := by
          simp only [N, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hs]
          field_simp; ring
        have hN2' : N.2 = (1 - s) * L.2 + s * U.2 := by
          simp only [N, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hN1' : N.1 = (1 - s) * L.1 + s * U.1 := by
          simp only [N, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hN2 : M.2 ≤ N.2 := by
          have e : α * N.1 + β * N.2 = (1 - s) * (α * L.1 + β * L.2) + s * (α * U.1 + β * U.2) := by
            rw [hN1', hN2']; ring
          have : α * M.1 + β * M.2 ≤ α * N.1 + β * N.2 := by
            rw [e]; nlinarith
          rw [hN1] at this
          have := le_of_mul_le_mul_left (by linarith : β * M.2 ≤ β * N.2) hβ
          exact this
        rcases hN2.lt_or_eq with h | h
        · have hNpos : 0 < N.2 := by linarith
          have hseg : M ∈ openSegment ℝ N (M.1, 0) := by
            refine ⟨M.2 / N.2, 1 - M.2 / N.2, div_pos hM2 hNpos, ?_, by ring, ?_⟩
            · rw [sub_pos, div_lt_one hNpos]; exact h
            · refine Prod.ext ?_ ?_
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hN1]; ring
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
          have := (hext N hNS _ hM0 hseg).1
          rw [this] at h; linarith
        · have hNM : N = M := Prod.ext hN1 h.symm
          have hseg : M ∈ openSegment ℝ L U :=
            ⟨1 - s, s, by linarith, hs0, by ring, hNM⟩
          have := (hext L hL U hU hseg).1
          rw [this] at hML; linarith
      -- the chain points
      set P : Fin (ch.θ + 1) → ℝ × ℝ := fun t => (∑ i ∈ ch.X t, r i, ∑ j ∈ ch.Y t, c j) with hP
      have hPext : ∀ t, P t ∈ S.extremePoints ℝ := fun t => (ch.extreme t).2.2
      have hPS : ∀ t, P t ∈ S := fun t => (hPext t).1
      have hP0S : ∀ t, (((P t).1, 0) : ℝ × ℝ) ∈ S := fun t => by
        have := hspS (ch.X t) ∅ (fun i _ j hj => absurd hj (Finset.notMem_empty j))
        simpa [P] using this
      have hx_anti : ∀ a b : Fin (ch.θ + 1), a < b → (P b).1 < (P a).1 := by
        intro a b hab
        have hss := ch.X_anti hab
        obtain ⟨i, hi1, hi2⟩ := Finset.exists_of_ssubset hss
        exact Finset.sum_lt_sum_of_subset hss.subset hi1 hi2 (hr i) (fun j _ _ => (hr j).le)
      have hy_mono : ∀ a b : Fin (ch.θ + 1), a < b → (P a).2 < (P b).2 := by
        intro a b hab
        have hss := ch.Y_mono hab
        obtain ⟨i, hi1, hi2⟩ := Finset.exists_of_ssubset hss
        exact Finset.sum_lt_sum_of_subset hss.subset hi1 hi2 (hc i) (fun j _ _ => (hc j).le)
      have hy_nn : ∀ t, 0 ≤ (P t).2 := fun t => Finset.sum_nonneg fun j _ => (hc j).le
      have hRk : ∀ k : Fin ch.θ, ch.Rk k = (P k.castSucc).1 - (P k.succ).1 := by
        intro k
        simp only [SinkhornHall.Supplement.ExtremeChain.Rk, SinkhornHall.Supplement.ExtremeChain.I, P]
        exact Finset.sum_sdiff_eq_sub (ch.X_anti (show k.castSucc < k.succ from Fin.castSucc_lt_succ)).subset
      have hCk : ∀ k : Fin ch.θ, ch.Ck k = (P k.succ).2 - (P k.castSucc).2 := by
        intro k
        simp only [SinkhornHall.Supplement.ExtremeChain.Ck, SinkhornHall.Supplement.ExtremeChain.J, P]
        exact Finset.sum_sdiff_eq_sub (ch.Y_mono (show k.castSucc < k.succ from Fin.castSucc_lt_succ)).subset
      have hRpos : ∀ k : Fin ch.θ, 0 < ch.Rk k := fun k => by
        rw [hRk]; linarith [hx_anti _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)]
      have hCpos : ∀ k : Fin ch.θ, 0 < ch.Ck k := fun k => by
        rw [hCk]; linarith [hy_mono _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)]
      have hKM : ∀ (α β M0 : ℝ), 0 ≤ M0 → (∀ t, α * (P t).1 + β * (P t).2 ≤ M0) →
          ∀ z ∈ S, α * z.1 + β * z.2 ≤ M0 := by
        intro α β M0 hM0 hbd z hz
        have hfin : (SinkhornHall.Supplement.stablePoints A r c).Finite := by
          apply (Set.finite_range (fun Q : Finset ι × Finset κ =>
            ((∑ i ∈ Q.1, r i, ∑ j ∈ Q.2, c j) : ℝ × ℝ))).subset
          rintro _ ⟨X, Y, _, rfl⟩; exact ⟨(X, Y), rfl⟩
        have hcomp : IsCompact S := hfin.isCompact_convexHull ℝ
        have hz' : z ∈ closure (convexHull ℝ (S.extremePoints ℝ)) := by
          rw [closure_convexHull_extremePoints hcomp hconvS]; exact hz
        have hT : IsClosed {z : ℝ × ℝ | α * z.1 + β * z.2 ≤ M0} :=
          isClosed_le (by fun_prop) continuous_const
        have hTc : Convex ℝ {z : ℝ × ℝ | α * z.1 + β * z.2 ≤ M0} := by
          intro x hx y hy a b ha hb hab
          simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
            smul_eq_mul] at *
          nlinarith
        have hsub : S.extremePoints ℝ ⊆ {z : ℝ × ℝ | α * z.1 + β * z.2 ≤ M0} := by
          intro e he
          have he' := extremePoints_convexHull_subset he
          obtain ⟨X, Y, hst, rfl⟩ := he'
          by_cases h0 : ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) = 0
          · rw [h0]; simp only [Set.mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
            exact hM0
          · obtain ⟨t, hXt, hYt⟩ := ch.complete X Y ⟨hst, h0, he⟩
            have := hbd t; simp only [P, hXt, hYt] at this; exact this
        exact closure_minimal (convexHull_min hsub hTc) hT hz'
      have conv : ∀ (R C : ℝ) (z : ℝ × ℝ), z.1 / R + z.2 / C = 1 / R * z.1 + 1 / C * z.2 := by
        intro R C z; ring
      have hchain : ∀ k : Fin ch.θ, ∀ t, (P t).1 / ch.Rk k + (P t).2 / ch.Ck k ≤
          (P k.castSucc).1 / ch.Rk k + (P k.castSucc).2 / ch.Ck k := by
        intro k t
        have hR := hRpos k; have hC := hCpos k
        have hks : k.castSucc < k.succ := Fin.castSucc_lt_succ
        have heq : (P k.succ).1 / ch.Rk k + (P k.succ).2 / ch.Ck k =
            (P k.castSucc).1 / ch.Rk k + (P k.castSucc).2 / ch.Ck k := by
          have e1 : (P k.castSucc).1 / ch.Rk k - (P k.succ).1 / ch.Rk k = 1 := by
            rw [← sub_div, ← hRk, div_self hR.ne']
          have e2 : (P k.succ).2 / ch.Ck k - (P k.castSucc).2 / ch.Ck k = 1 := by
            rw [← sub_div, ← hCk, div_self hC.ne']
          linarith
        by_contra hlt
        push_neg at hlt
        have hα : 0 < 1 / ch.Rk k := by positivity
        have hβ : 0 < 1 / ch.Ck k := by positivity
        rcases lt_trichotomy t k.castSucc with h1 | h1 | h1
        · apply H (P t) (P k.succ) (P k.castSucc) (hPS t) (hPS _) (hP0S _)
            (hx_anti _ _ hks) (hx_anti _ _ h1)
            (lt_of_le_of_lt (hy_nn t) (hy_mono _ _ h1)) _ _ hα hβ
            (by rw [← conv, ← conv]; linarith) (by rw [← conv, ← conv]; linarith) (hPext _)
        · rw [h1] at hlt; linarith
        · have hle : k.succ ≤ t := by
            rw [Fin.lt_def] at h1; rw [Fin.le_def]; simp only [Fin.coe_castSucc, Fin.val_succ] at h1 ⊢
            omega
          rcases lt_or_eq_of_le hle with h2 | h2
          · apply H (P k.castSucc) (P t) (P k.succ) (hPS _) (hPS t) (hP0S _)
              (hx_anti _ _ h2) (hx_anti _ _ hks)
              (lt_of_le_of_lt (hy_nn _) (hy_mono _ _ hks)) _ _ hα hβ
              (by rw [← conv, ← conv]; linarith) (by rw [← conv, ← conv]; linarith) (hPext _)
          · rw [← h2] at hlt; linarith
      refine ⟨fun k => ?_, ?_⟩
      · have hR := hRpos k; have hC := hCpos k
        have hks : k.castSucc < k.succ := Fin.castSucc_lt_succ
        have hstab : ∀ (X : Finset ι) (Y : Finset κ), SinkhornHall.IsStable A X Y →
            (∑ i ∈ X, r i) / ch.Rk k + (∑ j ∈ Y, c j) / ch.Ck k ≤
              (P k.castSucc).1 / ch.Rk k + (P k.castSucc).2 / ch.Ck k := by
          intro X Y hXY
          have M0nn : 0 ≤ (P k.castSucc).1 / ch.Rk k + (P k.castSucc).2 / ch.Ck k := by
            have := hy_nn k.castSucc
            have : 0 ≤ (P k.castSucc).1 := Finset.sum_nonneg fun i _ => (hr i).le
            positivity
          have := hKM (1 / ch.Rk k) (1 / ch.Ck k) _ M0nn
            (fun t => by rw [← conv]; exact hchain k t) _ (hspS X Y hXY)
          rw [← conv] at this; exact this
        have hIsub : ∀ i ∈ ch.I k, i ∈ ch.X k.castSucc ∧ i ∉ ch.X k.succ :=
          fun i hi => Finset.mem_sdiff.mp hi
        have hJsub : ∀ j ∈ ch.J k, j ∈ ch.Y k.succ ∧ j ∉ ch.Y k.castSucc :=
          fun j hj => Finset.mem_sdiff.mp hj
        have hblock : ∀ (X' : Finset {i // i ∈ ch.I k}) (Y' : Finset {j // j ∈ ch.J k}),
            (∀ i ∈ X', ∀ j ∈ Y', ¬ 0 < A i j) →
            (∑ i ∈ X', r i) / ch.Rk k + (∑ j ∈ Y', c j) / ch.Ck k ≤ 1 := by
          intro X' Y' hX'Y'
          have hYsub : ch.Y k.castSucc ⊆ ch.Y k.succ := (ch.Y_mono hks).subset
          have hst : SinkhornHall.IsStable A (ch.X k.succ ∪ X'.map (Function.Embedding.subtype _))
              (ch.Y k.castSucc ∪ Y'.map (Function.Embedding.subtype _)) := by
            intro i hi j hj
            rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
            · exact (ch.extreme k.succ).1 i hi j (hYsub hj)
            · obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
              exact (ch.extreme k.succ).1 i hi j' (hJsub _ j'.2).1
            · obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
              exact (ch.extreme k.castSucc).1 i' (hIsub _ i'.2).1 j hj
            · obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
              obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
              exact hX'Y' i' hi' j' hj'
          have hsX : ∑ i ∈ ch.X k.succ ∪ X'.map (Function.Embedding.subtype _), r i =
              (P k.succ).1 + ∑ i ∈ X', r i := by
            rw [Finset.sum_union, Finset.sum_map]
            · rfl
            rw [Finset.disjoint_left]; intro i hi hi2
            obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi2
            exact (hIsub _ i'.2).2 hi
          have hsY : ∑ j ∈ ch.Y k.castSucc ∪ Y'.map (Function.Embedding.subtype _), c j =
              (P k.castSucc).2 + ∑ j ∈ Y', c j := by
            rw [Finset.sum_union, Finset.sum_map]
            · rfl
            rw [Finset.disjoint_left]; intro j hj hj2
            obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj2
            exact (hJsub _ j'.2).2 hj
          have := hstab _ _ hst
          rw [hsX, hsY] at this
          have e1 : (P k.castSucc).1 = (P k.succ).1 + ch.Rk k := by rw [hRk]; ring
          rw [e1] at this
          rw [add_div, add_div, add_div, div_self hR.ne'] at this
          linarith
        have hp1 : ∑ i : {i // i ∈ ch.I k}, r i / ch.Rk k = 1 := by
          rw [← Finset.sum_div, Finset.sum_coe_sort (ch.I k) r]; exact div_self hR.ne'
        have hq1 : ∑ j : {j // j ∈ ch.J k}, c j / ch.Ck k = 1 := by
          rw [← Finset.sum_div, Finset.sum_coe_sort (ch.J k) c]; exact div_self hC.ne'
        refine scal {i // i ∈ ch.I k} {j // j ∈ ch.J k} (fun i j => A i.1 j.1) (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k)
          (fun i j => hA _ _) (fun i => div_pos (hr _) hR) (fun j => div_pos (hc _) hC) hp1 hq1 ?_ ?_
        · intro j
          by_contra hno; push_neg at hno
          have := hblock Finset.univ {j} (fun i _ j' hj' => by
            rw [Finset.mem_singleton] at hj'; subst hj'; exact not_lt.mpr (hno i))
          have eR : (∑ i ∈ ch.I k, r i) = ch.Rk k := rfl
          rw [Finset.sum_coe_sort (ch.I k) r, eR, div_self hR.ne', Finset.sum_singleton] at this
          have := div_pos (hc j) hC; linarith
        · intro X'
          show ∑ i ∈ X', r i / ch.Rk k ≤ ∑ j ∈ Finset.univ.filter (fun j : {j // j ∈ ch.J k} =>
            ∃ i : {i // i ∈ ch.I k}, i ∈ X' ∧ 0 < A i.1 j.1), c j / ch.Ck k
          have := hblock X' (Finset.univ \ Finset.univ.filter
              (fun j : {j // j ∈ ch.J k} => ∃ i : {i // i ∈ ch.I k}, i ∈ X' ∧ 0 < A i.1 j.1)) (by
            intro i hi j hj hpos
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hpos⟩))
          rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), Finset.sum_coe_sort (ch.J k) c] at this
          have e : (∑ j ∈ ch.J k, c j) = ch.Ck k := rfl
          rw [e, sub_div, div_self hC.ne'] at this
          rw [← Finset.sum_div, ← Finset.sum_div]; linarith
      · have cons : ∀ a b : Fin ch.θ, b.val = a.val + 1 → ch.Rk a / ch.Ck a < ch.Rk b / ch.Ck b := by
          intro a b hab
          have e1 : a.succ = b.castSucc := Fin.ext (by simp [hab])
          have hRa := hRpos a; have hCa := hCpos a; have hRb := hRpos b; have hCb := hCpos b
          rw [hRk a] at hRa; rw [hCk a] at hCa; rw [hRk b] at hRb; rw [hCk b] at hCb
          rw [hRk a, hCk a, hRk b, hCk b]
          rw [← e1] at hRb hCb ⊢
          by_contra hle; push_neg at hle
          rw [div_le_div_iff₀ hCb hCa] at hle
          have hx01 := hx_anti _ _ (show a.castSucc < a.succ from Fin.castSucc_lt_succ)
          have hx12 : (P b.succ).1 < (P a.succ).1 := by linarith
          have hy01 := hy_mono _ _ (show a.castSucc < a.succ from Fin.castSucc_lt_succ)
          have hy12 : (P a.succ).2 < (P b.succ).2 := by linarith
          apply H (P a.castSucc) (P b.succ) (P a.succ) (hPS _) (hPS _) (hP0S _) hx12 hx01
            (lt_of_le_of_lt (hy_nn _) hy01) ((P b.succ).2 - (P a.castSucc).2)
            ((P a.castSucc).1 - (P b.succ).1) (by linarith) (by linarith) (by nlinarith)
            (by nlinarith) (hPext _)
        have gen : ∀ d : ℕ, ∀ a b : Fin ch.θ, b.val = a.val + d + 1 →
            ch.Rk a / ch.Ck a < ch.Rk b / ch.Ck b := by
          intro d
          induction d with
          | zero => intro a b h; exact cons a b (by omega)
          | succ d ih =>
            intro a b h
            have hlt : a.val + d + 1 < ch.θ := by omega
            exact (ih a ⟨a.val + d + 1, hlt⟩ rfl).trans (cons _ b (by simp only; omega))
        intro a b hab
        exact gen (b.val - a.val - 1) a b (by rw [Fin.lt_def] at hab; omega)
