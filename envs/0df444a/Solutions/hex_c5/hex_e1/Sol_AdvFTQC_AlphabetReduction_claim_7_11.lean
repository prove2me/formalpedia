-- Prove2me | solution 1 for AdvFTQC.AlphabetReduction.claim_7_11
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:18:32.520809+00:00
-- url     : https://prove2.me/submissions/e6dae09e-3b9c-4c45-b722-f4f5401cb247

import Mathlib
import Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending

open scoped BigOperators Matrix
open AdvFTQC.AlphabetReduction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
open AdvFTQC.Gadgets

theorem apply_eq_liouville {X Y : Type} [Fintype X] [DecidableEq X] (O : SupOp F X Y) (σ : Op F X)
    (y y' : Y → F) : O σ y y' = ∑ a, ∑ a', liouville O (y, y') (a, a') * σ a a' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  have : Matrix.single a a' (σ a a') = σ a a' • Matrix.single a a' (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- the block of `ρ` at fixed external labels -/
def blk {X L : Type} (ρ : Op F (X ⊕ L)) (r r' : L → F) : Op F X :=
  Matrix.of fun a a' => ρ (Sum.elim a r) (Sum.elim a' r')

theorem tensorId_apply {X Y L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    (O : SupOp F X Y) (ρ : Op F (X ⊕ L)) (y y' : (Y ⊕ L) → F) :
    tensorId O L ρ y y' = O (blk ρ (y ∘ Sum.inr) (y' ∘ Sum.inr)) (y ∘ Sum.inl) (y' ∘ Sum.inl) := by
  rw [apply_eq_liouville O]
  show (∑ x : (X ⊕ L) → F, ∑ x' : (X ⊕ L) → F,
    (liouville O (y ∘ Sum.inl, y' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
      liouville (LinearMap.id : SupOp F L L) (y ∘ Sum.inr, y' ∘ Sum.inr)
        (x ∘ Sum.inr, x' ∘ Sum.inr)) * ρ x x') = _
  let e := (Equiv.sumArrowEquivProdArrow X L F).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (y ∘ Sum.inr)]
  · rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single (y' ∘ Sum.inr)]
    · simp [e, liouville, blk, Equiv.sumArrowEquivProdArrow, Matrix.single_apply]
    · intro r' _ hr'
      simp [e, liouville, Equiv.sumArrowEquivProdArrow, Matrix.single_apply, hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun x' _ => ?_
    simp [e, liouville, Equiv.sumArrowEquivProdArrow, Matrix.single_apply, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tensorId_comp {X Y Z L : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype L] [DecidableEq L] (A : SupOp F Y Z) (B : SupOp F X Y) :
    tensorId (A ∘ₗ B) L = tensorId A L ∘ₗ tensorId B L := by
  refine LinearMap.ext fun ρ => ?_
  refine Matrix.ext fun y y' => ?_
  rw [LinearMap.comp_apply, tensorId_apply, tensorId_apply, LinearMap.comp_apply]
  have : blk ((tensorId B L) ρ) (y ∘ Sum.inr) (y' ∘ Sum.inr)
      = B (blk ρ (y ∘ Sum.inr) (y' ∘ Sum.inr)) := by
    refine Matrix.ext fun a a' => ?_
    simp only [blk, Matrix.of_apply]
    rw [tensorId_apply]
    rfl
  rw [this]
end

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
open AdvFTQC.Gadgets
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem cfZMap_apply (g : (A → F) → (B → F)) (ζ : (A → F) → ℂ) (ρ : Op F A) (y y' : B → F) :
    cfZMap g ζ ρ y y' = ∑ x, if y = g x ∧ y' = g x then ζ x * ρ x x else 0 := by
  show (∑ x : A → F, ∑ x' : A → F,
    (if x = x' ∧ y = g x ∧ y' = g x then ζ x else 0) * ρ x x') = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · by_cases h : y = g x ∧ y' = g x
    · simp [h]
    · simp [h]
  · intro x' _ hx'
    simp [Ne.symm hx']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem basisMapSup_apply (h : (A → F) → (B → F)) (σ : Op F A) (y y' : B → F) :
    basisMapSup h σ y y' = ∑ z, ∑ z', if y = h z ∧ y' = h z' then σ z z' else 0 := by
  show (∑ z : A → F, ∑ z' : A → F,
    (if y = h z ∧ y' = h z' then (1:ℂ) else 0) * σ z z') = _
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  split_ifs <;> simp

theorem cfZ_comp (h : (B → F) → (C → F)) (ξ : (B → F) → ℂ) (g : (A → F) → (B → F))
    (ζ : (A → F) → ℂ) :
    cfZMap h ξ ∘ₗ cfZMap g ζ = cfZMap (h ∘ g) (fun x => ξ (g x) * ζ x) := by
  refine LinearMap.ext fun ρ => Matrix.ext fun y y' => ?_
  rw [LinearMap.comp_apply, cfZMap_apply, cfZMap_apply]
  simp only [cfZMap_apply]
  have : ∀ z : B → F, (if y = h z ∧ y' = h z then
      ξ z * ∑ x, (if z = g x ∧ z = g x then ζ x * ρ x x else 0) else 0)
      = ∑ x, if z = g x then (if y = h (g x) ∧ y' = h (g x) then ξ (g x) * ζ x * ρ x x else 0)
        else 0 := by
    intro z
    by_cases hz : y = h z ∧ y' = h z
    · rw [if_pos hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : z = g x
      · subst hx; simp [hz, mul_assoc]
      · simp [hx]
    · rw [if_neg hz]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : z = g x
      · subst hx; simp [hz]
      · simp [hx]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Function.comp]

theorem bm_comp (h : (B → F) → (C → F)) (g : (A → F) → (B → F)) (ζ : (A → F) → ℂ) :
    basisMapSup h ∘ₗ cfZMap g ζ = cfZMap (h ∘ g) ζ := by
  refine LinearMap.ext fun ρ => Matrix.ext fun y y' => ?_
  rw [LinearMap.comp_apply, basisMapSup_apply, cfZMap_apply]
  simp only [cfZMap_apply]
  have : ∀ z z' : B → F, (if y = h z ∧ y' = h z' then
      ∑ x, (if z = g x ∧ z' = g x then ζ x * ρ x x else 0) else 0)
      = ∑ x, if z = g x then (if z' = g x then
          (if y = h (g x) ∧ y' = h (g x) then ζ x * ρ x x else 0) else 0) else 0 := by
    intro z z'
    by_cases hz : y = h z ∧ y' = h z'
    · rw [if_pos hz]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : z = g x
      · by_cases hx' : z' = g x
        · subst hx; subst hx'; simp [hz]
        · simp [hx, hx']
      · simp [hx]
    · rw [if_neg hz]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : z = g x
      · by_cases hx' : z' = g x
        · subst hx; subst hx'; simp [hz]
        · simp [hx']
      · simp [hx]
  simp only [this]
  rw [Finset.sum_congr rfl (fun z _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (g x)]
  · simp [Function.comp]
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

end

section
variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Algebra F F']
open AdvFTQC.Gadgets

theorem cfLogical_eq {K : Type} [Fintype K] [DecidableEq K] (φ : (K → F) ≃ₗ[F] F') (b : ℕ)
    (f : (Fin b → F') → (Fin b → F')) (ζb : ((Σ _ : Fin b, K) → F) → ℂ) :
    cfLogical φ b f (fun w => ζb ((phiLabels (Fin b) φ).symm w))
      = cfZMap (fun x => (phiLabels (Fin b) φ).symm (f (phiLabels (Fin b) φ x))) ζb := by
  refine LinearMap.ext fun ρ => Matrix.ext fun y y' => ?_
  rw [cfZMap_apply]
  set e := phiLabels (Fin b) φ
  show (cfZMap f (fun w => ζb (e.symm w)) (Matrix.reindex e e ρ)) (e y) (e y') = _
  rw [cfZMap_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have : (e y = f (e x) ∧ e y' = f (e x)) ↔ (y = e.symm (f (e x)) ∧ y' = e.symm (f (e x))) := by
    rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  simp only [this]
end

theorem solution (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
    [Algebra F F'] (u n : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i)
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ)
    (hκ : (κ : ℝ) ≤ (((n / 8 : ℕ) : ℝ) ^ u) ^ ((1 : ℝ) / 3) / 4)
    (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)) (hsuit : IsSuitableFT 𝒞 (dPar n))
    (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
    (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀') (hC₀ : InFam 𝒞 id C₀)
    (K : Finset (Fin u → Fin (n / 8))) (hK : K.card = κ) (φ : (↥K → F) ≃ₗ[F] F')
    (b : ℕ) (Bin : Finset (Fin b))
    (xmin : ((Fin u → Fin n) → F) → (↥K → F)) (hxmin : IsXmin (restrictCode C₀ K) xmin)
    (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ))
    (P : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, Fin u → Fin n) (Σ _ : Fin b, Fin u → Fin n)) (hP : AdvFTQC.Gadgets.IsPauliSup P)
    (hPa : IsAvoiding (blockBad b Bin fun _ => lamMax u n) (AdvFTQC.Gadgets.supSupp P))
    (ζs : Fin b → ((Fin u → Fin n) → F) → ℂ)
    (f : (Fin b → F') → (Fin b → F')) (Enc0 : (↥K → F) →ₗ[F] ((Fin u → Fin n) → F))
    (hEnc0 : IsEnc0 (restrictCode C₀ K) Enc0)
    (ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ) (Lb : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K))
    (hLb : AdvFTQC.Gadgets.IsPauliSup Lb) (hLbsupp : AdvFTQC.Gadgets.supSupp Lb ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin))
    (h710 : ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (cfZMap (xminPow b xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (cfZMap id ζb ∘ₗ Lb) (Fin ℓ) ρ) :
    ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (AdvFTQC.ErrorCorrection.cfZOn (cfMap b Enc0 φ f xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (basisMapSup (enc0Pow b Enc0) ∘ₗ
        cfLogical φ b f (fun w => ζb ((phiLabels (Fin b) φ).symm w)) ∘ₗ Lb) (Fin ℓ) ρ := by
  obtain ⟨c, hc⟩ := h710
  refine ⟨c, ?_⟩
  have E1 : AdvFTQC.ErrorCorrection.cfZOn (cfMap b Enc0 φ f xmin)
        (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))
      = cfZMap (fun z => enc0Pow b Enc0 ((phiLabels (Fin b) φ).symm (f (phiLabels (Fin b) φ z))))
          (fun _ => 1) ∘ₗ
        cfZMap (xminPow b xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩)) := by
    rw [cfZ_comp]
    simp only [one_mul]
    rfl
  have E2 : basisMapSup (enc0Pow b Enc0) ∘ₗ
        cfLogical φ b f (fun w => ζb ((phiLabels (Fin b) φ).symm w)) ∘ₗ Lb
      = cfZMap (fun z => enc0Pow b Enc0 ((phiLabels (Fin b) φ).symm (f (phiLabels (Fin b) φ z))))
          (fun _ => 1) ∘ₗ (cfZMap id ζb ∘ₗ Lb) := by
    rw [cfLogical_eq, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, bm_comp, cfZ_comp]
    simp only [one_mul]
    rfl
  rw [E1, E2, tensorId_comp, LinearMap.comp_apply, hc, map_smul]
  simp only [tensorId_comp, LinearMap.comp_apply]
