-- Prove2me | solution 1 for GlobalTheory.Poinc.OrbTrace.cm_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:04:22.15261+00:00
-- url     : https://prove2.me/submissions/4d93a056-5b1e-4e2e-80dd-ac5a31b661f9

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_ac.hex_a2.Thm_GlobalTheory_Poinc_OrbTrace_cm_symm
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_Poinc_OrbTrace_cm_trans
import Theorems.hex_d4.hex_70.Thm_GlobalTheory_Poinc_OrbTrace_cm_map
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {N : ℕ}
namespace GlobalTheory.Poinc.OrbTrace
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] (γ : X →ₗ[ℤ] X) (hγ : (N : ℤ) ∣ LinearMap.det γ - 1) {x y : X}
    (h : CongMod N (γ x) (γ y)) : CongMod N x y := by
  classical
  let b := Module.finBasis ℤ X
  let δ : X →ₗ[ℤ] X := Matrix.toLin b b (LinearMap.toMatrix b b γ).adjugate
  have hδ : ∀ z, δ (γ z) = LinearMap.det γ • z := by
    intro z
    have : δ ∘ₗ γ = LinearMap.det γ • LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, Matrix.adjugate_mul, LinearMap.det_toMatrix, map_smul,
        LinearMap.toMatrix_id]
    exact LinearMap.congr_fun this z
  obtain ⟨d, hd⟩ := hγ
  have h1 : ∀ z, CongMod N (δ (γ z)) z := fun z => ⟨d • z, by
    rw [hδ, sub_eq_iff_eq_add'.1 hd, add_smul, one_smul, mul_smul, natCast_zsmul]⟩
  exact cm_trans (cm_symm (h1 x)) (cm_trans (cm_map δ h) (h1 y))
end GlobalTheory.Poinc.OrbTrace
