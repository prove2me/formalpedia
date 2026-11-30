-- Prove2me | solution 1 for UpperTheory.Esk.finite_system_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:31:02.658371+00:00
-- url     : https://prove2.me/submissions/ee725a34-0f00-4563-99e3-d1b8df5e08c9

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
import Theorems.hex_7e.hex_ad.Thm_UpperTheory_Esk_Fin0Aux_nat_le_one
import Theorems.hex_e9.hex_4b.Thm_UpperTheory_Esk_Fin0Aux_iter
import Theorems.hex_21.hex_85.Thm_UpperTheory_Esk_Fin0Aux_lam_apply
import Theorems.hex_6d.hex_21.Thm_UpperTheory_Esk_Fin0Aux_factors
import Theorems.hex_ad.hex_87.Thm_UpperTheory_Esk_Fin0Aux_count_rep
import Theorems.hex_08.hex_23.Thm_UpperTheory_Esk_Fin0Aux_prod_rep
import Theorems.hex_ec.hex_48.Thm_UpperTheory_Esk_Fin0Aux_prod_near_one
import Theorems.hex_dc.hex_6c.Thm_UpperTheory_Esk_Fin0Aux_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.Sys → UpperTheory.Esk.Fin0 := by
  intro hSys ν l hl hνl J V V' _ _ _ _ _ _ _ T T' hT hT' L ε ρ hρ hε hW f s hf0 hfs hsL
  classical
  obtain ⟨S, m, hS, hm, hmsum, htr⟩ := hSys J V T hT
  obtain ⟨S', m', hS', hm', -, htr'⟩ := hSys J V' T' hT'

  have intV : ∀ u ∈ S, (∀ j ∈ L, u j ≠ 0) → ∀ j, ν (u j) ≤ 1 := fun u hu huL j =>
    integral ν L S (fun s => (m s : ℂ)) (fun W hW' => by rw [← htr W]; exact (hW W 1 le_rfl hW').1) u hu
      (Nat.cast_ne_zero.2 (by have := hm u hu; omega)) huL j
  have intV' : ∀ u ∈ S', (∀ j ∈ L, u j ≠ 0) → ∀ j, ν (u j) ≤ 1 := fun u hu huL j =>
    integral ν L S' (fun s => (m' s : ℂ)) (fun W hW' => by rw [← htr' W]; exact (hW W 1 le_rfl hW').2.1) u hu
      (Nat.cast_ne_zero.2 (by have := hm' u hu; omega)) huL j
  have hsS : s ∈ S := (hS s).2 ⟨f, hf0, hfs⟩
  have hs0 : ∀ j ∈ L, s j ≠ 0 := fun j hj h => by have := hsL j hj; rw [h, map_zero] at this; exact zero_ne_one this
  have hsint : ∀ j, ν (s j) ≤ 1 := intV s hsS hs0
  by_contra hcon
  push_neg at hcon
  have hS'nc : ∀ u ∈ S', ∃ j, 1 ≤ ν (u j - s j) := by
    intro u hu
    obtain ⟨f', hf', hu'⟩ := (hS' u).1 hu
    exact hcon f' u hf' hu'
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have hS'e : S' = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
      obtain ⟨j, -⟩ := hS'nc u hu; exact (IsEmpty.false j).elim
    have hd1 : 1 ≤ Module.finrank ℂ V :=
      hmsum ▸ (hm s hsS).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hsS)
    have hεd := hε _ hd1 le_rfl
    obtain ⟨r, hr⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt zero_le hεd) hρ
    have := (hW [] (r + 1) (by omega) (fun j _ => (IsEmpty.false j).elim)).2.2
    rw [htr, htr', hS'e, Finset.sum_empty, sub_zero] at this
    simp only [List.map_nil, List.prod_nil, mul_one] at this
    rw [← Nat.cast_sum, hmsum] at this
    exact absurd this (not_le.2 (max_lt hεd ((pow_le_pow_of_le_one zero_le hρ.le (by omega)).trans_lt hr)))

  let NC : Finset (J → ℂ) := (S ∪ S').filter fun u => (∀ j ∈ L, u j ≠ 0) ∧ ∃ j, 1 ≤ ν (u j - s j)
  have hNC : ∀ u ∈ NC, ∃ j, 1 ≤ ν (u j - s j) := fun u hu => (Finset.mem_filter.1 hu).2.2
  choose! jn hjn using hNC
  have hNCint : ∀ u ∈ NC, ∀ j, ν (u j) ≤ 1 := by
    intro u hu j
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hu
    rcases Finset.mem_union.1 h1 with h | h
    · exact intV u h h2 j
    · exact intV' u h h2 j
  have hne : ∀ u ∈ NC, s (jn u) - u (jn u) ≠ 0 := by
    intro u hu h
    have := hjn u hu
    rw [Valuation.map_sub_swap, h, map_zero] at this
    exact absurd this (by simp)
  let Fl : List (ℂ × J × ℂ) := NC.toList.map fun v =>
    ((s (jn v) - v (jn v))⁻¹, jn v, -(v (jn v) * (s (jn v) - v (jn v))⁻¹))
  have hFl : ∀ f ∈ Fl, ν f.1 ≤ 1 ∧ ν f.2.2 ≤ 1 := by
    intro f hf
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hf
    have hv' := Finset.mem_toList.1 hv
    have h1 : ν (s (jn v) - v (jn v))⁻¹ ≤ 1 := by
      rw [map_inv₀, Valuation.map_sub_swap]; exact inv_le_one_of_one_le₀ (hjn v hv')
    refine ⟨h1, ?_⟩
    rw [Valuation.map_neg, Valuation.map_mul]
    calc ν (v (jn v)) * ν (s (jn v) - v (jn v))⁻¹ ≤ 1 * 1 := mul_le_mul' (hNCint v hv' _) h1
      _ = 1 := one_mul 1
  let G : (J → ℂ) → ℂ := fun u => (L.toList.map u).prod * (Fl.map fun f => f.1 * u f.2.1 + f.2.2).prod
  have hG0 : ∀ u ∈ S ∪ S', (∃ j, 1 ≤ ν (u j - s j)) → G u = 0 := by
    intro u hu hnc
    by_cases hI : ∀ j ∈ L, u j ≠ 0
    · have huNC : u ∈ NC := Finset.mem_filter.2 ⟨hu, hI, hnc⟩
      apply mul_eq_zero_of_right
      apply List.prod_eq_zero
      refine List.mem_map.2 ⟨((s (jn u) - u (jn u))⁻¹, jn u, -(u (jn u) * (s (jn u) - u (jn u))⁻¹)), ?_, ?_⟩
      · exact List.mem_map.2 ⟨u, Finset.mem_toList.2 huNC, rfl⟩
      · simp only; ring
    · push_neg at hI
      obtain ⟨j, hj, hj0⟩ := hI
      apply mul_eq_zero_of_left
      apply List.prod_eq_zero
      exact List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, hj0⟩
  let Cinv : ℂ := (L.toList.map fun j => (s j)⁻¹).prod
  have hCinv : ν Cinv = 1 := by
    have : ∀ l' : List J, (∀ j ∈ l', j ∈ L) → ν (l'.map fun j => (s j)⁻¹).prod = 1 := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons j l' ih =>
        rw [List.map_cons, List.prod_cons, Valuation.map_mul, map_inv₀, hsL j (hl' j List.mem_cons_self),
          ih fun i hi => hl' i (List.mem_cons_of_mem _ hi)]
        simp
    exact this _ fun j hj => Finset.mem_toList.1 hj

  let cong : Finset (J → ℂ) := S.filter fun u => ∀ j, ν (u j - s j) < 1
  have hcong : ∀ u ∈ cong, ν (Cinv * G u - 1) < 1 := by
    intro u hu
    have hu' := (Finset.mem_filter.1 hu).2
    have e : Cinv * G u = ((L.toList.map fun j => u j * (s j)⁻¹) ++
        (Fl.map fun f => f.1 * u f.2.1 + f.2.2)).prod := by
      rw [List.prod_append, List.prod_map_mul]
      simp only [G, Cinv]; ring
    rw [e]
    apply prod_near_one
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have hsj := hs0 j (Finset.mem_toList.1 hj)
      rw [show u j * (s j)⁻¹ - 1 = (u j - s j) * (s j)⁻¹ by field_simp, Valuation.map_mul, map_inv₀,
        hsL j (Finset.mem_toList.1 hj), inv_one, mul_one]
      exact hu' j
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hf
      have hv' := Finset.mem_toList.1 hv
      have hn0 := hne v hv'
      simp only
      rw [show (s (jn v) - v (jn v))⁻¹ * u (jn v) + -(v (jn v) * (s (jn v) - v (jn v))⁻¹) - 1 =
          (u (jn v) - s (jn v)) * (s (jn v) - v (jn v))⁻¹ by field_simp; ring]
      rw [Valuation.map_mul]
      have h1 : ν (s (jn v) - v (jn v))⁻¹ ≤ 1 := by
        rw [map_inv₀, Valuation.map_sub_swap]; exact inv_le_one_of_one_le₀ (hjn v hv')
      calc ν (u (jn v) - s (jn v)) * ν (s (jn v) - v (jn v))⁻¹ ≤ ν (u (jn v) - s (jn v)) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hu' _
  set d : ℕ := ∑ u ∈ cong, m u with hd
  have hscong : s ∈ cong := Finset.mem_filter.2 ⟨hsS, fun j => by simp⟩
  have hd1 : 1 ≤ d := (hm s hsS).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hscong)
  have hd2 : d ≤ Module.finrank ℂ V := hmsum ▸ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hεd := hε d hd1 hd2
  have hd0 : 0 < ν (d : ℂ) := lt_of_le_of_lt zero_le hεd

  let τ : ℝ≥0 := cong.sup fun u => ν (Cinv * G u - 1)
  have hτ : τ < 1 := by
    rw [Finset.sup_lt_iff zero_lt_one]
    exact hcong
  set θ : ℝ≥0 := max (max (ν (l : ℂ)) τ) ρ with hθdef
  have hθ : θ < 1 := max_lt (max_lt hνl hτ) hρ
  obtain ⟨a, ha⟩ := NNReal.exists_pow_lt_of_lt_one hd0 hθ
  set n : ℕ := l ^ a with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl.ne_zero)

  have hbound : ν ((lam S (fun u => (m u : ℂ)) - lam S' (fun u => (m' u : ℂ))) fun u => G u ^ n) ≤ max ε (ρ ^ n) := by
    have key := factors ν (lam S (fun u => (m u : ℂ)) - lam S' (fun u => (m' u : ℂ)))
      (fun W => ∀ j ∈ L, n ≤ W.count j)
      (fun W j hW i hi => by rw [List.count_append]; have := hW i hi; omega) (max ε (ρ ^ n))
      (fun W hW' => by
        rw [LinearMap.sub_apply, lam_apply, lam_apply, ← htr W, ← htr' W]
        exact (hW W n hn1 hW').2.2)
      ((List.replicate n Fl).flatten) (by
        intro f hf
        obtain ⟨l', hl', hfl⟩ := List.mem_flatten.1 hf
        rw [List.eq_of_mem_replicate hl'] at hfl
        exact hFl f hfl)
      ((List.replicate n L.toList).flatten) (by
        intro j hj
        rw [count_rep]
        have : 1 ≤ L.toList.count j := List.count_pos_iff.2 (Finset.mem_toList.2 hj)
        nlinarith)
    convert key using 3
    funext u
    rw [prod_rep, prod_rep, mul_pow]

  have hval : Cinv ^ n * ((lam S (fun u => (m u : ℂ)) - lam S' (fun u => (m' u : ℂ))) fun u => G u ^ n) =
      (d : ℂ) + ∑ u ∈ cong, (m u : ℂ) * ((1 + (Cinv * G u - 1)) ^ n - 1) := by
    rw [LinearMap.sub_apply, lam_apply, lam_apply, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have h2 : ∑ u ∈ S', Cinv ^ n * ((m' u : ℂ) * G u ^ n) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [hG0 u (Finset.mem_union_right _ hu) (hS'nc u hu), zero_pow (by omega)]
      ring
    have h1 : ∑ u ∈ S, Cinv ^ n * ((m u : ℂ) * G u ^ n) = ∑ u ∈ cong, (m u : ℂ) * (Cinv * G u) ^ n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs with hc
      · ring
      · push_neg at hc
        rw [hG0 u (Finset.mem_union_left _ hu) (by obtain ⟨j, hj⟩ := hc; exact ⟨j, hj⟩), zero_pow (by omega)]
        ring
    rw [h1, h2, sub_zero, hd]
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hsmall : ν (∑ u ∈ cong, (m u : ℂ) * ((1 + (Cinv * G u - 1)) ^ n - 1)) ≤ θ ^ a := by
    apply Valuation.map_sum_le
    intro u hu
    rw [Valuation.map_mul]
    have hx := hcong u hu
    have h1 := iter ν l hl hνl _ hx a
    have hle : ν (Cinv * G u - 1) ≤ τ := Finset.le_sup (f := fun u => ν (Cinv * G u - 1)) hu
    calc ν (m u : ℂ) * ν ((1 + (Cinv * G u - 1)) ^ n - 1)
        ≤ 1 * (max (ν (l : ℂ)) (ν (Cinv * G u - 1)) ^ a * 1) :=
          mul_le_mul' (nat_le_one ν _) (h1.trans (mul_le_mul' le_rfl hx.le))
      _ ≤ θ ^ a := by
          rw [one_mul, mul_one]
          exact pow_le_pow_left₀ zero_le ((max_le_max le_rfl hle).trans (le_max_left _ _)) a
  have hρn : ρ ^ n ≤ θ ^ a :=
    (pow_le_pow_of_le_one zero_le hρ.le (Nat.lt_pow_self hl.one_lt).le).trans
      (pow_le_pow_left₀ zero_le (le_max_right _ _) a)
  have hdeq : (d : ℂ) = Cinv ^ n * ((lam S (fun u => (m u : ℂ)) - lam S' (fun u => (m' u : ℂ))) fun u => G u ^ n) -
      ∑ u ∈ cong, (m u : ℂ) * ((1 + (Cinv * G u - 1)) ^ n - 1) := by
    rw [hval]; ring
  have hfin : ν (d : ℂ) ≤ max (max ε (ρ ^ n)) (θ ^ a) := by
    rw [hdeq]
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul, Valuation.map_pow, hCinv, one_pow, one_mul]
      exact hbound.trans (le_max_left _ _)
    · exact hsmall.trans (le_max_right _ _)
  have : max (max ε (ρ ^ n)) (θ ^ a) < ν (d : ℂ) := max_lt (max_lt hεd (hρn.trans_lt ha)) ha
  exact absurd hfin (not_le.2 this)
end UpperTheory.Esk
