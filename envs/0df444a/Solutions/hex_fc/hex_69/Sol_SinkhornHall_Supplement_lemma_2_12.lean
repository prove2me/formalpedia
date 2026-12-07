-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:02:40.550201+00:00
-- url     : https://prove2.me/submissions/c08ae851-ecdd-4e38-8ae1-5028c247bace

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 2.12.**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 2.12, p.9: "(1) D(N‖R(N)) = D(N1‖r) for N ∈ M.
(2) D(N*‖M*) = D(p*‖r) = inf_{p∈P} D(p‖r)", where (M*, N*) is the Sinkhorn limit (the limit of
(2.6), Theorem 2.10), "p* := N*1" and P is (2.9).

Setting of §2 (pp.4–5, p.8): `A` is a nonnegative `n × m` matrix with neither zero rows nor
zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not assumed.

**Formalization Note.** `D` is `matKL` / `klDiv` in `EReal`; the infimum is the `EReal`
infimum over `P = marginalPolytope A c`. The Sinkhorn limit enters as a hypothesis: part (2) holds
for every pair `(M*, N*)` that `(M_k, N_k)` converges to (Theorem 2.10 says it converges). For an
`N ∈ M` with a zero row the paper's `R(N)` is undefined; there `rowNormMat` puts a zero row, and
both sides of (1) get no contribution from that row. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    (∀ N ∈ supportSpace A, matKL N (rowNormMat r N) = SinkhornHall.klDiv (fun i => ∑ j, N i j) r) ∧
    (∀ Mstar Nstar : Matrix ι κ ℝ, Tendsto (sinkhornM A r c) atTop (𝓝 Mstar) →
      Tendsto (sinkhornN A r c) atTop (𝓝 Nstar) →
      matKL Nstar Mstar = SinkhornHall.klDiv (fun i => ∑ j, Nstar i j) r ∧
      SinkhornHall.klDiv (fun i => ∑ j, Nstar i j) r =
        ⨅ p ∈ marginalPolytope A c, SinkhornHall.klDiv p r) := by
          classical
          have hxlog : ∀ x y : ℝ, 0 ≤ x → 0 < y → x - y ≤ x * Real.log (x / y) := by
            intro x y hx hy
            rcases hx.eq_or_lt with h | h
            · subst h; simp; linarith
            · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hy)
              rw [inv_div] at h1
              have h2 : x * (1 - y / x) = x - y := by field_simp
              rw [← h2]
              exact mul_le_mul_of_nonneg_left h1 h.le
          have hnn : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ i j, 0 ≤ X i j := by
            intro X hX i j
            rcases (hA i j).eq_or_lt with h | h
            · rw [(hX i j).1 h.symm]
            · exact ((hX i j).2 h).le
          have hrs : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ i, 0 < ∑ j, X i j := by
            intro X hX i
            obtain ⟨j, hj⟩ := hrow i
            exact lt_of_lt_of_le ((hX i j).2 hj)
              (Finset.single_le_sum (fun j _ => hnn X hX i j) (Finset.mem_univ j))
          have hcs : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ j, 0 < ∑ i, X i j := by
            intro X hX j
            obtain ⟨i, hi⟩ := hcol j
            exact lt_of_lt_of_le ((hX i j).2 hi)
              (Finset.single_le_sum (f := fun i => X i j) (fun i _ => hnn X hX i j) (Finset.mem_univ i))
          have hRpat : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ i j, (A i j = 0 → rowNormMat r X i j = 0) ∧ (0 < A i j → 0 < rowNormMat r X i j) := by
            intro X hX i j
            refine ⟨fun h => ?_, fun h => ?_⟩
            · simp [rowNormMat, (hX i j).1 h]
            · exact mul_pos (div_pos (hr i) (hrs X hX i)) ((hX i j).2 h)
          have hCpat : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ i j, (A i j = 0 → colNormMat c X i j = 0) ∧ (0 < A i j → 0 < colNormMat c X i j) := by
            intro X hX i j
            refine ⟨fun h => ?_, fun h => ?_⟩
            · simp [colNormMat, (hX i j).1 h]
            · exact mul_pos (div_pos (hc j) (hcs X hX j)) ((hX i j).2 h)
          have hRrow : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ i, ∑ j, rowNormMat r X i j = r i := by
            intro X hX i
            simp only [rowNormMat]
            rw [← Finset.mul_sum, div_mul_cancel₀ _ (hrs X hX i).ne']
          have hCcol : ∀ X : Matrix ι κ ℝ, (∀ i j, (A i j = 0 → X i j = 0) ∧ (0 < A i j → 0 < X i j)) →
              ∀ j, ∑ i, colNormMat c X i j = c j := by
            intro X hX j
            simp only [colNormMat]
            rw [← Finset.mul_sum, div_mul_cancel₀ _ (hcs X hX j).ne']
          have hApat : ∀ i j, (A i j = 0 → A i j = 0) ∧ (0 < A i j → 0 < A i j) := fun i j => ⟨id, id⟩
          have hNpat : ∀ k, ∀ i j, (A i j = 0 → sinkhornN A r c k i j = 0) ∧
              (0 < A i j → 0 < sinkhornN A r c k i j) := by
            intro k
            induction k with
            | zero => exact hCpat A hApat
            | succ k ih => exact hCpat _ (hRpat _ ih)
          have hNcol : ∀ k j, ∑ i, sinkhornN A r c k i j = c j := by
            intro k j
            cases k with
            | zero => exact hCcol A hApat j
            | succ k => exact hCcol _ (hRpat _ (hNpat k)) j
          have hkl : ∀ p : ι → ℝ, SinkhornHall.klDiv p r =
              ((∑ i, p i * Real.log (p i / r i) : ℝ) : EReal) := by
            intro p
            unfold SinkhornHall.klDiv
            rw [if_neg]
            rintro ⟨i, hi, _⟩
            exact (hr i).ne' hi
          have part1 : ∀ N ∈ supportSpace A, matKL N (rowNormMat r N) =
              SinkhornHall.klDiv (fun i => ∑ j, N i j) r := by
            intro N hN
            obtain ⟨hN0, hNnn⟩ := hN
            have hNn : ∀ i j, 0 ≤ N i j := by
              intro i j
              rcases (hA i j).eq_or_lt with h | h
              · rw [hN0 i j h.symm]
              · exact hNnn i j h
            have hpos : ∀ i j, 0 < N i j → 0 < ∑ j', N i j' := fun i j h =>
              lt_of_lt_of_le h (Finset.single_le_sum (fun j _ => hNn i j) (Finset.mem_univ j))
            rw [hkl]
            unfold matKL SinkhornHall.klDiv
            rw [if_neg]
            · congr 1
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              simp only
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rcases (hNn i j).eq_or_lt with h | h
              · rw [← h]; simp
              · congr 1
                have hs := hpos i j h
                have h1 := hs.ne'
                have h2 := h.ne'
                have h3 := (hr i).ne'
                simp only [rowNormMat]
                congr 1
                field_simp
            · rintro ⟨⟨i, j⟩, h1, h2⟩
              simp only [rowNormMat] at h1 h2
              have := mul_pos (div_pos (hr i) (hpos i j h2)) h2
              linarith
          refine ⟨part1, ?_⟩
          intro Mstar Nstar hM hN
          have hNij : ∀ i j, Tendsto (fun k => sinkhornN A r c k i j) atTop (𝓝 (Nstar i j)) := by
            intro i j
            exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hN i) j
          have hMij : ∀ i j, Tendsto (fun k => sinkhornM A r c k i j) atTop (𝓝 (Mstar i j)) := by
            intro i j
            exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM i) j
          have hsk : ∀ i, Tendsto (fun k => ∑ j, sinkhornN A r c k i j) atTop (𝓝 (∑ j, Nstar i j)) :=
            fun i => tendsto_finsetSum _ (fun j _ => hNij i j)
          have hNs0 : ∀ i j, A i j = 0 → Nstar i j = 0 := by
            intro i j h
            have e : (fun k => sinkhornN A r c k i j) = fun _ => 0 := funext (fun k => (hNpat k i j).1 h)
            have h1 := hNij i j
            rw [e] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
          have hNsnn : ∀ i j, 0 ≤ Nstar i j := fun i j =>
            ge_of_tendsto' (hNij i j) (fun k => hnn _ (hNpat k) i j)
          have hNscol : ∀ j, ∑ i, Nstar i j = c j := by
            intro j
            have h1 : Tendsto (fun k => ∑ i, sinkhornN A r c k i j) atTop (𝓝 (∑ i, Nstar i j)) :=
              tendsto_finsetSum _ (fun i _ => hNij i j)
            have e : (fun k => ∑ i, sinkhornN A r c k i j) = fun _ => c j := funext (fun k => hNcol k j)
            rw [e] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
          have hNsupp : Nstar ∈ supportSpace A := ⟨hNs0, fun i j _ => hNsnn i j⟩
          have hpstar : (fun i => ∑ j, Nstar i j) ∈ marginalPolytope A c :=
            ⟨Nstar, ⟨hNsupp, hNscol⟩, fun i => rfl⟩
          have hMeq : ∀ i j, Nstar i j ≠ 0 → Mstar i j = rowNormMat r Nstar i j := by
            intro i j hne
            have hpos : 0 < ∑ j', Nstar i j' :=
              lt_of_lt_of_le (lt_of_le_of_ne (hNsnn i j) (Ne.symm hne))
                (Finset.single_le_sum (fun j _ => hNsnn i j) (Finset.mem_univ j))
            have h1 : Tendsto (fun k => sinkhornM A r c k i j) atTop
                (𝓝 (r i / (∑ j', Nstar i j') * Nstar i j)) :=
              ((tendsto_const_nhds.div (hsk i) hpos.ne').mul (hNij i j))
            exact tendsto_nhds_unique (hMij i j) h1
          have hMK : matKL Nstar Mstar = matKL Nstar (rowNormMat r Nstar) := by
            have hcond : (∃ p : ι × κ, Mstar p.1 p.2 = 0 ∧ 0 < Nstar p.1 p.2) ↔
                (∃ p : ι × κ, rowNormMat r Nstar p.1 p.2 = 0 ∧ 0 < Nstar p.1 p.2) := by
              constructor
              · rintro ⟨p, h1, h2⟩
                exact ⟨p, by rwa [← hMeq p.1 p.2 h2.ne'], h2⟩
              · rintro ⟨p, h1, h2⟩
                exact ⟨p, by rwa [hMeq p.1 p.2 h2.ne'], h2⟩
            have hsum : ∑ p : ι × κ, Nstar p.1 p.2 * Real.log (Nstar p.1 p.2 / Mstar p.1 p.2) =
                ∑ p : ι × κ, Nstar p.1 p.2 * Real.log (Nstar p.1 p.2 / rowNormMat r Nstar p.1 p.2) := by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              by_cases h : Nstar p.1 p.2 = 0
              · simp [h]
              · rw [hMeq p.1 p.2 h]
            unfold matKL SinkhornHall.klDiv
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (hcond.mp h1) h2
            · exact absurd (hcond.mpr h2) h1
            · rw [hsum]
          refine ⟨hMK.trans (part1 Nstar hNsupp), ?_⟩
          have hmain : ∀ p ∈ marginalPolytope A c,
              ∑ i, (∑ j, Nstar i j) * Real.log ((∑ j, Nstar i j) / r i) ≤
                ∑ i, p i * Real.log (p i / r i) := by
            rintro p ⟨N, ⟨⟨hN0, hNnn⟩, hNc⟩, hp⟩
            have hNn : ∀ i j, 0 ≤ N i j := by
              intro i j
              rcases (hA i j).eq_or_lt with h | h
              · rw [hN0 i j h.symm]
              · exact hNnn i j h
            have hpnn : ∀ i, 0 ≤ p i := fun i => by
              rw [hp i]; exact Finset.sum_nonneg (fun j _ => hNn i j)
            have hpsum : ∑ i, p i = ∑ j, c j := by
              simp_rw [hp]
              exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hNc j)
            obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ k, G k = ∑ i, (∑ j, sinkhornN A r c k i j) *
                Real.log ((∑ j, sinkhornN A r c k i j) / r i) := ⟨_, fun _ => rfl⟩
            obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ k, Φ k = ∑ i, ∑ j, N i j *
                Real.log (N i j / sinkhornM A r c k i j) := ⟨_, fun _ => rfl⟩
            obtain ⟨G0, hG0⟩ : ∃ x : ℝ, x = ∑ i, p i * Real.log (p i / r i) := ⟨_, rfl⟩
            obtain ⟨Gs, hGs⟩ : ∃ x : ℝ, x = ∑ i, (∑ j, Nstar i j) * Real.log ((∑ j, Nstar i j) / r i) :=
              ⟨_, rfl⟩
            rw [← hG0, ← hGs]
            have hlow : ∀ k, -∑ i, r i ≤ Φ k := by
              intro k
              have hMpat := hRpat _ (hNpat k)
              have hMr : ∀ i, ∑ j, sinkhornM A r c k i j = r i := hRrow _ (hNpat k)
              rw [hΦ]
              have e : -∑ i, r i = ∑ i, ∑ j, -(sinkhornM A r c k i j) := by
                simp only [Finset.sum_neg_distrib, hMr]
              rw [e]
              refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
              rcases (hA i j).eq_or_lt with h | h
              · rw [hN0 i j h.symm]
                have : sinkhornM A r c k i j = 0 := (hMpat i j).1 h.symm
                simp [this]
              · have hMp : 0 < sinkhornM A r c k i j := (hMpat i j).2 h
                have := hxlog _ _ (hNn i j) hMp
                linarith [hNn i j]
            have hstep : ∀ k, G (k+1) - G0 ≤ Φ k - Φ (k+1) := by
              intro k
              have hMpat := hRpat _ (hNpat k)
              have hMr : ∀ i, ∑ j, sinkhornM A r c k i j = r i := hRrow _ (hNpat k)
              have hN'pat := hNpat (k+1)
              have hM'pat := hRpat _ (hNpat (k+1))
              obtain ⟨q, hqdef⟩ : ∃ f : κ → ℝ, ∀ j, f j = ∑ i, sinkhornM A r c k i j := ⟨_, fun _ => rfl⟩
              obtain ⟨s', hs'def⟩ : ∃ f : ι → ℝ, ∀ i, f i = ∑ j, sinkhornN A r c (k+1) i j :=
                ⟨_, fun _ => rfl⟩
              have hq : ∀ j, 0 < q j := fun j => by rw [hqdef]; exact hcs _ hMpat j
              have hs' : ∀ i, 0 < s' i := fun i => by rw [hs'def]; exact hrs _ hN'pat i
              have hN'eq : ∀ i j, sinkhornN A r c (k+1) i j = c j / q j * sinkhornM A r c k i j := by
                intro i j; rw [hqdef]; rfl
              have hM'eq : ∀ i j, sinkhornM A r c (k+1) i j = r i / s' i * sinkhornN A r c (k+1) i j := by
                intro i j; rw [hs'def]; rfl
              have hs'sum : ∑ i, s' i = ∑ j, c j := by
                simp_rw [hs'def]
                exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hNcol (k+1) j)
              have hA' : Φ k - Φ (k+1) = ∑ i, ∑ j, N i j * ((Real.log (r i) - Real.log (s' i)) +
                  (Real.log (c j) - Real.log (q j))) := by
                rw [hΦ, hΦ, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rcases (hA i j).eq_or_lt with h | h
                · rw [hN0 i j h.symm]; simp
                · rcases (hNn i j).eq_or_lt with h' | h'
                  · rw [← h']; simp
                  · have hMp : 0 < sinkhornM A r c k i j := (hMpat i j).2 h
                    have hM'p : 0 < sinkhornM A r c (k+1) i j := (hM'pat i j).2 h
                    have hlogM' : Real.log (sinkhornM A r c (k+1) i j) = Real.log (r i) - Real.log (s' i) +
                        (Real.log (c j) - Real.log (q j)) + Real.log (sinkhornM A r c k i j) := by
                      rw [hM'eq, hN'eq, Real.log_mul (div_pos (hr i) (hs' i)).ne'
                        (mul_pos (div_pos (hc j) (hq j)) hMp).ne',
                        Real.log_mul (div_pos (hc j) (hq j)).ne' hMp.ne',
                        Real.log_div (hr i).ne' (hs' i).ne', Real.log_div (hc j).ne' (hq j).ne']
                      ring
                    rw [Real.log_div h'.ne' hMp.ne', Real.log_div h'.ne' hM'p.ne', hlogM']
                    ring
              have hB : ∑ i, ∑ j, N i j * ((Real.log (r i) - Real.log (s' i)) +
                  (Real.log (c j) - Real.log (q j))) = ∑ i, p i * (Real.log (r i) - Real.log (s' i)) +
                  ∑ j, c j * (Real.log (c j) - Real.log (q j)) := by
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [← Finset.sum_mul, hp i]
                · refine Finset.sum_comm.trans (Finset.sum_congr rfl (fun j _ => ?_))
                  rw [← Finset.sum_mul, hNc j]
              have hI : -G0 ≤ ∑ i, p i * (Real.log (r i) - Real.log (s' i)) := by
                have hh : ∀ i, -(p i * Real.log (p i / r i)) + (p i - s' i) ≤
                    p i * (Real.log (r i) - Real.log (s' i)) := by
                  intro i
                  rcases (hpnn i).eq_or_lt with h | h
                  · rw [← h]; simp; linarith [hs' i]
                  · have h1 := hxlog _ _ h.le (hs' i)
                    rw [Real.log_div h.ne' (hs' i).ne'] at h1
                    rw [Real.log_div h.ne' (hr i).ne']
                    rw [mul_sub] at h1 ⊢
                    rw [mul_sub]
                    linarith
                calc -G0 = ∑ i, (-(p i * Real.log (p i / r i)) + (p i - s' i)) := by
                        rw [hG0, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpsum, hs'sum,
                          Finset.sum_neg_distrib]; ring
                  _ ≤ _ := Finset.sum_le_sum (fun i _ => hh i)
              have hII : G (k+1) ≤ ∑ j, c j * (Real.log (c j) - Real.log (q j)) := by
                have e1 : ∑ j, c j * (Real.log (c j) - Real.log (q j)) = ∑ i, ∑ j,
                    sinkhornN A r c (k+1) i j * (Real.log (c j) - Real.log (q j)) := by
                  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans Finset.sum_comm
                  rw [← hNcol (k+1) j, Finset.sum_mul]
                have e2 : G (k+1) = ∑ i, ∑ j, (sinkhornN A r c (k+1) i j * Real.log (s' i / r i) +
                    sinkhornN A r c (k+1) i j - s' i / r i * sinkhornM A r c k i j) := by
                  rw [hG]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                    hMr i, ← hs'def i, div_mul_cancel₀ _ (hr i).ne']
                  ring
                rw [e1, e2]
                refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
                rcases (hA i j).eq_or_lt with h | h
                · rw [(hN'pat i j).1 h.symm,
                    show sinkhornM A r c k i j = 0 from (hMpat i j).1 h.symm]
                  simp
                · have hMp : 0 < sinkhornM A r c k i j := (hMpat i j).2 h
                  have hN'p : 0 < sinkhornN A r c (k+1) i j := (hN'pat i j).2 h
                  have hy : 0 < s' i / r i * sinkhornM A r c k i j := mul_pos (div_pos (hs' i) (hr i)) hMp
                  have key := hxlog _ _ hN'p.le hy
                  have hlog : Real.log (sinkhornN A r c (k+1) i j / (s' i / r i * sinkhornM A r c k i j)) =
                      (Real.log (c j) - Real.log (q j)) - Real.log (s' i / r i) := by
                    rw [hN'eq, mul_div_mul_right _ _ hMp.ne',
                      Real.log_div (div_pos (hc j) (hq j)).ne' (div_pos (hs' i) (hr i)).ne',
                      Real.log_div (hc j).ne' (hq j).ne']
                  rw [hlog, mul_sub] at key
                  linarith
              rw [hA', hB]
              linarith
            have hGt : Tendsto G atTop (𝓝 Gs) := by
              rw [show G = fun k => ∑ i, (∑ j, sinkhornN A r c k i j) *
                Real.log ((∑ j, sinkhornN A r c k i j) / r i) from funext hG, hGs]
              refine tendsto_finsetSum _ (fun i _ => ?_)
              have hf : Continuous (fun x : ℝ => x * Real.log (x / r i)) := by
                have e : (fun x : ℝ => x * Real.log (x / r i)) =
                    fun x => r i * ((x / r i) * Real.log (x / r i)) := by
                  funext x
                  rw [← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ x (hr i).ne']
                rw [e]
                exact continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const _))
              exact (hf.tendsto _).comp (hsk i)
            by_contra hcon
            push Not at hcon
            have hε : 0 < (Gs - G0) / 2 := by linarith
            have hev := hGt.eventually (lt_mem_nhds (show G0 + (Gs - G0) / 2 < Gs by linarith))
            obtain ⟨K, hK⟩ := eventually_atTop.1 hev
            have hind : ∀ n : ℕ, Φ (K + n) ≤ Φ K - n * ((Gs - G0) / 2) := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                have h1 := hstep (K + n)
                have h2 := hK (K + n + 1) (by omega)
                show Φ (K + n + 1) ≤ _
                push_cast
                linarith
            obtain ⟨n, hn⟩ := exists_nat_gt ((Φ K + ∑ i, r i) / ((Gs - G0) / 2))
            rw [div_lt_iff₀ hε] at hn
            have := hlow (K + n)
            have := hind n
            linarith
          rw [hkl]
          apply le_antisymm
          · refine le_iInf₂ (fun p hp => ?_)
            rw [hkl]
            exact EReal.coe_le_coe_iff.mpr (hmain p hp)
          · exact (iInf₂_le _ hpstar).trans_eq (hkl _)
