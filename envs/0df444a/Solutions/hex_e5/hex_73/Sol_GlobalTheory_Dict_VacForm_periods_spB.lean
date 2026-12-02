-- Prove2me | solution 1 for GlobalTheory.Dict.VacForm.periods_spB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:32.140699+00:00
-- url     : https://prove2.me/submissions/1a686f67-6119-4055-9bfa-5520cdf3d8b7

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocycl
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_f9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuum
import Theorems.hex_df.hex_67.Thm_GlobalTheory_Dict_VacForm_spB_mem
import Theorems.hex_4d.hex_71.Thm_GlobalTheory_Dict_VacForm_hMat_mul_per
import Theorems.hex_35.hex_95.Thm_GlobalTheory_SW_UnAct_tauMat_mem
import Theorems.hex_41.hex_44.Thm_GlobalTheory_SiegelAction_symplectic_action
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.Dict.VacForm
theorem _root_.solution (hs : IsSympl X bas) {b : Fin g ⊕ Fin g → Fin r → E}
    (hb : ∀ i j, EF X (b i) (b j) = -(omegaStd (Pi.single i 1) (Pi.single j 1) : ℤ))
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) {h τ : Matrix (Fin g) (Fin g) ℂ}
    (hh : h = (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i)⁻¹)
    (hτ : τ = h * (Matrix.of fun i k => pv X idx x (b (Sum.inr k)) i)) :
    IsUnit h.det ∧ τ ∈ Siegel (Fin g) ∧
      h = ((spDen (spB X bas b) (tauMat X bas idx x))⁻¹)ᵀ * hMat X bas idx x ∧
      τ = spAct (spB X bas b) (tauMat X bas idx x) ∧
      ∀ i, h *ᵥ pv X idx x (b (Sum.inl i)) = Pi.single i 1 ∧
        h *ᵥ pv X idx x (b (Sum.inr i)) = τ *ᵥ Pi.single i 1 := by
  have hσ : spB X bas b ∈ symplecticGroup (Fin g) ℚ := spB_mem hs hb
  have hτ₀ : tauMat X bas idx x ∈ Siegel (Fin g) := UnAct.tauMat_mem (idx := idx) hs hx
  obtain ⟨hdet, hS', -, -, -⟩ :=
    SiegelAction.symplectic_action (Fin g) (spB X bas b) hσ (tauMat X bas idx x) hτ₀
  have e1 : hMat X bas idx x * (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i) =
      (spDen (spB X bas b) (tauMat X bas idx x))ᵀ := hMat_mul_per idx hs b hx Sum.inl
  have e2 : hMat X bas idx x * (Matrix.of fun i k => pv X idx x (b (Sum.inr k)) i) =
      (qm (spB X bas b).toBlocks₁₁ * tauMat X bas idx x + qm (spB X bas b).toBlocks₁₂)ᵀ :=
    hMat_mul_per idx hs b hx Sum.inr
  have hD : IsUnit (spDen (spB X bas b) (tauMat X bas idx x)).det := isUnit_iff_ne_zero.mpr hdet
  have hdetP := congrArg Matrix.det e1
  rw [Matrix.det_mul, Matrix.det_transpose] at hdetP
  have hP1u : IsUnit (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i).det :=
    isUnit_of_mul_isUnit_right (hdetP ▸ hD)
  have hinv : (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i)⁻¹ =
      ((spDen (spB X bas b) (tauMat X bas idx x))⁻¹)ᵀ * hMat X bas idx x := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc, e1, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hD,
      Matrix.transpose_one]
  have hh' := hh.trans hinv
  have hP1 : h * (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i) = 1 := by
    rw [hh]; exact Matrix.nonsing_inv_mul _ hP1u
  have hτ' : τ = spAct (spB X bas b) (tauMat X bas idx x) := by
    rw [hτ, hh', Matrix.mul_assoc, e2, ← Matrix.transpose_mul]
    exact hS'.1
  refine ⟨Matrix.isUnit_det_of_right_inverse hP1, hτ' ▸ hS', hh', hτ', fun i => ⟨?_, ?_⟩⟩
  · have col : pv X idx x (b (Sum.inl i)) =
        (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i) *ᵥ Pi.single i 1 := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [col, Matrix.mulVec_mulVec, hP1, Matrix.one_mulVec]
  · have col : pv X idx x (b (Sum.inr i)) =
        (Matrix.of fun i k => pv X idx x (b (Sum.inr k)) i) *ᵥ Pi.single i 1 := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [col, Matrix.mulVec_mulVec, ← hτ]
end GlobalTheory.Dict.VacForm
