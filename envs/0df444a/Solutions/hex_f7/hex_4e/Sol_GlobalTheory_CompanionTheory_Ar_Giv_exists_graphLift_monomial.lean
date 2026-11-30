-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.exists_graphLift_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:17:04.94105+00:00
-- url     : https://prove2.me/submissions/ccd4dc2a-a953-43de-8816-9d9ac8366afb

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_16.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_baseDeg_add
import Theorems.hex_13.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Giv_expDeg_add
import Theorems.hex_27.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_i2bdeg_single
import Theorems.hex_09.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isMultiHomog_X_single
import Theorems.hex_b0.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isMultiHomog_one
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c9.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_one_6a94195931fa
import Theorems.hex_07.hex_36.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul__08bacea3b256
import Theorems.hex_c5.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2bdeg_add
import Theorems.hex_f6.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_one
import Theorems.hex_64.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {g : (Σ k, ι₂ k) → MRing ι} {δ : K₂ → K → ℕ}
    (hg : ∀ q, IsMultiHomog (g q) (δ q.1)) (m : (Σ k, Sum.elim ι ι₂ k) →₀ ℕ) :
    ∃ h : MRing ι, IsMultiHomog h (baseDeg δ (i2bdeg m)) ∧
      graphLift g (monomial m 1) = monomial (expDeg (i2bdeg m)) h := by
  classical
  have h0 : ∃ h : MRing ι, IsMultiHomog h (baseDeg δ (i2bdeg (0 : (Σ k, Sum.elim ι ι₂ k) →₀ ℕ))) ∧
      graphLift g (monomial 0 1) = monomial (expDeg (i2bdeg (0 : (Σ k, Sum.elim ι ι₂ k) →₀ ℕ))) h := by
    have e : i2bdeg (0 : (Σ k, Sum.elim ι ι₂ k) →₀ ℕ) = 0 := by
      funext k
      simp [i2bdeg]
    refine ⟨1, ?_, ?_⟩
    · rw [e]
      have : baseDeg δ (0 : K ⊕ K₂ → ℕ) = 0 := by
        funext k
        simp [baseDeg]
      rw [this]
      exact isMultiHomog_one
    · rw [e]
      have : expDeg (0 : K ⊕ K₂ → ℕ) = 0 := by
        ext k
        simp [expDeg]
      rw [this]
      have e1 : (monomial 0 1 : MRing (Sum.elim ι ι₂)) = 1 := rfl
      rw [e1, map_one]
      rfl
  have hadd : ∀ m₁ m₂ : (Σ k, Sum.elim ι ι₂ k) →₀ ℕ,
      (∃ h : MRing ι, IsMultiHomog h (baseDeg δ (i2bdeg m₁)) ∧
        graphLift g (monomial m₁ 1) = monomial (expDeg (i2bdeg m₁)) h) →
      (∃ h : MRing ι, IsMultiHomog h (baseDeg δ (i2bdeg m₂)) ∧
        graphLift g (monomial m₂ 1) = monomial (expDeg (i2bdeg m₂)) h) →
      ∃ h : MRing ι, IsMultiHomog h (baseDeg δ (i2bdeg (m₁ + m₂))) ∧
        graphLift g (monomial (m₁ + m₂) 1) = monomial (expDeg (i2bdeg (m₁ + m₂))) h := by
    rintro m₁ m₂ ⟨h₁, hh₁, e₁⟩ ⟨h₂, hh₂, e₂⟩
    refine ⟨h₁ * h₂, ?_, ?_⟩
    · rw [i2bdeg_add, baseDeg_add]
      exact isMultiHomog_mul' hh₁ hh₂
    · have : (monomial (m₁ + m₂) 1 : MRing (Sum.elim ι ι₂)) = monomial m₁ 1 * monomial m₂ 1 := by
        rw [monomial_mul, one_mul]
      rw [this, map_mul, e₁, e₂, monomial_mul, i2bdeg_add, expDeg_add]
  have hone : ∀ p : Σ k, Sum.elim ι ι₂ k,
      ∃ h : MRing ι, IsMultiHomog h (baseDeg δ (i2bdeg (Finsupp.single p 1))) ∧
        graphLift g (monomial (Finsupp.single p 1) 1) =
          monomial (expDeg (i2bdeg (Finsupp.single p 1))) h := by
    intro p
    refine ⟨graphForm g p, ?_, ?_⟩
    · rcases p with ⟨k₀ | k₀, i⟩
      · have : baseDeg δ (i2bdeg (Finsupp.single (⟨.inl k₀, i⟩ : Σ k, Sum.elim ι ι₂ k) 1)) =
            i2bdeg (Finsupp.single (⟨k₀, i⟩ : Σ k, ι k) 1) := by
          funext k
          simp [baseDeg, i2bdeg_single]
        rw [this]
        exact isMultiHomog_X_single _
      · have : baseDeg δ (i2bdeg (Finsupp.single (⟨.inr k₀, i⟩ : Σ k, Sum.elim ι ι₂ k) 1)) = δ k₀ := by
          funext k
          simp [baseDeg, i2bdeg_single]
        rw [this]
        exact hg ⟨k₀, i⟩
    · have e : expDeg (i2bdeg (Finsupp.single p 1)) = graphExp p := by
        ext k
        rcases p with ⟨k₀ | k₀, i⟩
        · simp [expDeg, i2bdeg_single, graphExp]
        · simp [expDeg, i2bdeg_single, graphExp, Finsupp.single_apply]
      rw [e]
      have e1 : (monomial (Finsupp.single p 1) 1 : MRing (Sum.elim ι ι₂)) = X p := rfl
      rw [e1]
      simp [graphLift]
  induction m using Finsupp.induction_linear with
  | zero => exact h0
  | add m₁ m₂ i₁ i₂ => exact hadd _ _ i₁ i₂
  | single p e =>
    induction e with
    | zero => simpa using h0
    | succ e ih =>
      rw [Finsupp.single_add]
      exact hadd _ _ ih (hone p)
end GlobalTheory.CompanionTheory.Ar.Giv
