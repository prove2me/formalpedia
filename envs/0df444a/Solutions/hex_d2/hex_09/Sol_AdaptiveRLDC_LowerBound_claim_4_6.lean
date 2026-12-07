-- Prove2me | solution 1 for AdaptiveRLDC.LowerBound.claim_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:20:26.673968+00:00
-- url     : https://prove2.me/submissions/12590422-dd1d-4fec-9749-292f75509819

import Definitions.hex_c7.hex_ff.Def_AdaptiveRLDC_LowerBound_CappedEstimator

open scoped BigOperators
noncomputable section

namespace AdaptiveRLDC.LowerBound.Claim46

open Classical

lemma monomial_nonneg {n : ℕ} (x : Cube n) (S : Sets n) : 0 ≤ monomial x S :=
  Finset.prod_nonneg (fun i _ => by split <;> norm_num)

lemma monomial_mono {n : ℕ} {x y : Cube n} (hxy : x ≤ y) (S : Sets n) :
    monomial x S ≤ monomial y S := by
  unfold monomial
  apply Finset.prod_le_prod
  · intro i _; split <;> norm_num
  · intro i _
    have h := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all <;> exact absurd h (not_le.mpr Bool.false_lt_true)

lemma htTerm_mono_x {n : ℕ} {μ : Sets n → ℝ} (hμ : ∀ S, 0 ≤ μ S) {p : ℝ} (hp : 0 < p)
    {x y : Cube n} (hxy : x ≤ y) (S : Sets n) : htTerm μ p x S ≤ htTerm μ p y S :=
  mul_le_mul_of_nonneg_left (monomial_mono hxy S) (div_nonneg (hμ S) (pow_nonneg hp.le _))

lemma htTerm_mono_ρ {n : ℕ} {μ μ' : Sets n → ℝ} (h : ∀ S, μ S ≤ μ' S) {p : ℝ} (hp : 0 < p)
    (x : Cube n) (S : Sets n) : htTerm μ p x S ≤ htTerm μ' p x S :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h S) (pow_nonneg hp.le _))
    (monomial_nonneg x S)

lemma cht_le_ht {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) : cht μ p Γ x ≤ ht μ p x := by
  apply csSup_le (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
  rintro v ⟨w, hw, rfl⟩
  exact Finset.sum_le_sum (fun S _ => (hw.1 S).2)

lemma cht_mono_x {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) {x y : Cube n} (hxy : x ≤ y) :
    cht μ p Γ x ≤ cht μ p Γ y := by
  apply csSup_le_csSup (chtValues_bddAbove μ p Γ y) (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
  rintro v ⟨w, hw, rfl⟩
  exact ⟨w, ⟨fun S => ⟨(hw.1 S).1, (hw.1 S).2.trans (htTerm_mono_x hμ.1 hp hxy S)⟩, hw.2⟩, rfl⟩

lemma cht_mono_ρ {n : ℕ} {μ μ' : Sets n → ℝ} (hμ : IsSubdistribution μ)
    (h : ∀ S, μ S ≤ μ' S) {p Γ : ℝ} (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) :
    cht μ p Γ x ≤ cht μ' p Γ x := by
  apply csSup_le_csSup (chtValues_bddAbove μ' p Γ x) (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
  rintro v ⟨w, hw, rfl⟩
  exact ⟨w, ⟨fun S => ⟨(hw.1 S).1, (hw.1 S).2.trans (htTerm_mono_ρ h hp x S)⟩, hw.2⟩, rfl⟩

lemma monomial_update_of_not_mem {n : ℕ} (x : Cube n) (i : Fin n) (b c : Bool)
    {S : Sets n} (hi : i ∉ S) :
    monomial (Function.update x i b) S = monomial (Function.update x i c) S := by
  unfold monomial
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Function.update_of_ne hji]

lemma cht_deriv_le {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) (i : Fin n) :
    cht μ p Γ (Function.update x i true) ≤ cht μ p Γ (Function.update x i false) + Γ := by
  show sSup (chtValues μ p Γ _) ≤ _
  apply csSup_le (chtValues_nonempty μ hμ p Γ hp hΓ.le _)
  rintro v ⟨w, hw, rfl⟩
  set w' : Sets n → ℝ := fun S => if i ∈ S then 0 else w S with hw'
  have hfeas : CHTFeasible μ p Γ (Function.update x i false) w' := by
    refine ⟨fun S => ?_, fun j => ?_⟩
    · by_cases hiS : i ∈ S
      · simp only [hw', hiS, if_true]
        exact ⟨le_rfl, mul_nonneg (div_nonneg (hμ.1 S) (pow_nonneg hp.le _))
          (monomial_nonneg _ S)⟩
      · simp only [hw', hiS, if_false]
        refine ⟨(hw.1 S).1, (hw.1 S).2.trans (le_of_eq ?_)⟩
        unfold htTerm
        rw [monomial_update_of_not_mem x i true false hiS]
    · refine le_trans (Finset.sum_le_sum fun S _ => ?_) (hw.2 j)
      by_cases hjS : j ∈ S
      · simp only [hjS, if_true, hw']
        split
        · exact (hw.1 S).1
        · exact le_rfl
      · simp [hjS]
  have hle : ∑ S, w' S ≤ cht μ p Γ (Function.update x i false) :=
    le_csSup (chtValues_bddAbove μ p Γ _) ⟨w', hfeas, rfl⟩
  have hsplit : ∑ S, w S = ∑ S, w' S + ∑ S : Sets n, (if i ∈ S then w S else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hiS : i ∈ S <;> simp [hw', hiS]
  rw [hsplit]
  linarith [hw.2 i]

end AdaptiveRLDC.LowerBound.Claim46

open AdaptiveRLDC.LowerBound AdaptiveRLDC.LowerBound.Claim46 in
theorem solution {n : ℕ} (ρ ρ' : Sets n → ℝ)
    (hρ : IsSubdistribution ρ) (hρ' : IsSubdistribution ρ')
    (p Γ : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hΓ : 0 < Γ) :
    (∀ x, cht ρ p Γ x ≤ ht ρ p x) ∧
    (∀ ν : Cube n → ℝ, FuchsVdGraaf.IsProbDist ν →
      mean ν (cht ρ p Γ) ≤ mean ν (ht ρ p)) ∧
    (∀ x y : Cube n, x ≤ y → cht ρ p Γ x ≤ cht ρ p Γ y) ∧
    (∀ x i, 0 ≤ discreteDerivative (cht ρ p Γ) i x ∧
      discreteDerivative (cht ρ p Γ) i x ≤ Γ) ∧
    ((∀ S, ρ S ≤ ρ' S) → ∀ x, cht ρ p Γ x ≤ cht ρ' p Γ x) := by
  refine ⟨fun x => cht_le_ht hρ hp hΓ x, fun ν hν => ?_, fun x y hxy => cht_mono_x hρ hp hΓ hxy,
    fun x i => ⟨?_, ?_⟩, fun h x => cht_mono_ρ hρ h hp hΓ x⟩
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (cht_le_ht hρ hp hΓ x) (hν.1 x)
  · unfold discreteDerivative
    rw [sub_nonneg]
    apply cht_mono_x hρ hp hΓ
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  · unfold discreteDerivative
    linarith [cht_deriv_le hρ hp hΓ x i]
