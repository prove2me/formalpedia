-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.exists_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:23.714613+00:00
-- url     : https://prove2.me/submissions/af30020a-3eb7-4be4-8fdd-f01164489f9c

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_44.hex_01.Thm_GlobalTheory_ThetaInValues_isGenSec_of_flat
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_ThetaInValues_toStk_vF
import Theorems.hex_be.hex_3f.Thm_GlobalTheory_ThetaInValues_toStk_sF
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_96.hex_b9.Thm_GlobalTheory_ThetaCompare_pt_snd
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
open ThetaCompare CommPairing
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (y : (TF (R := R) F).left)
namespace GlobalTheory.ThetaInValues
theorem _root_.solution : ∃ (th : LB.Sec (LPow D.P.A D.P.L 1 (TF (R := R) F))) (ρ : Fˣ), IsGenSec D.P.A D.P.L 1 th ∧
    ∀ x, sval (φ := fun _ : Fin 1 => (snd (TF (R := R) F) D.P.A).left) (ε := fun _ => 1) th
      (ptSecT D.P.A (ν.eA x)).left y ν.J = sR y (N.th x * ρ) := by
  have hJ := good ν y
  have flat : ((algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))).Flat :=
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ (nonZeroDivisors R)))
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  obtain ⟨th, hth, vth⟩ := isGenSec_of_flat _ flat D.P ν.th ν.th_gen (jFK (R := R) F ≫ jK R)
    (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  have vρ := toStk_vF (M := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig (TF (R := R) F).hom hJ
  refine ⟨th, Units.mk0 _ fun h => Units.ne_zero _ (vρ.symm.trans ((congrArg (toStk y) h).trans (map_zero _))), hth,
    fun x => (vth _ _ y _ hJ).trans ?_⟩
  rw [← Over.comp_left, pt_snd]
  exact (toStk_sF ν.th (ν.eA x).left hJ).symm.trans (congrArg (toStk y) (ν.th_eq x).symm)
end GlobalTheory.ThetaInValues
