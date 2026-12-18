-- Prove2me | solution 1 for GlobalTheory.UPoinc.USum.exists_cofactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:03:17.214305+00:00
-- url     : https://prove2.me/submissions/3666cb5f-14b1-45a8-9f32-84cd56188597

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameOfUSame
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_c3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemValueEqRootMulThetaConstant
import Definitions.hex_56.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenNonemptyCrystallineTrait
import Definitions.hex_76.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernel
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsUnitaryClassicalTraitStatement
import Definitions.hex_f4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmetic
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_62.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNormsStatement
import Definitions.hex_bf.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisAutConjugateFieldPointsCoverStatement
import Definitions.hex_b1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThetaFourierClassSumsDeeperIntegral
import Theorems.hex_13.hex_00.Thm_GlobalTheory_UPoinc_USum_level_dvd
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}
variable {X₁ : USetup C} (D : UDeep X₁)
namespace GlobalTheory.UPoinc.USum
theorem _root_.solution : ∃ d, d ≠ 0 ∧ D.X.S.r * D.X.S.N = d * (X₁.S.r * X₁.S.N) ∧
    D.X.S.r * D.X.S.N / (X₁.S.r * X₁.S.N) = d := by
  refine ⟨_, fun h => ?_, (Nat.div_mul_cancel (level_dvd D)).symm, rfl⟩
  have := Nat.div_mul_cancel (level_dvd D)
  rw [h, zero_mul] at this
  exact NeZero.ne _ this.symm
end GlobalTheory.UPoinc.USum
