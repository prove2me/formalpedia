-- Prove2me | solution 1 for GlobalTheory.LieFrameCoord.tanMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:07:01.611339+00:00
-- url     : https://prove2.me/submissions/8ca021b5-5da9-4c82-9d4a-c26d00536630

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_a4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdLieMatrixSmoothCommGroup
import Theorems.hex_c3.hex_d6.Thm_GlobalTheory_LieFrameCoord_tv_tanMap
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_c5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tv_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.LieFrameCoord
open ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj
variable {X0 : Scheme.{0}} {A : Over X0} [GrpObj A] [IsCommMonObj A]
variable {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (x0 : Sp R ⟶ X0) (x' : Sp R' ⟶ X0)
  (hx : spMap g ≫ x0 = x')
variable {g x0 x' hx}
variable (g x0 x' hx)
variable {g x0 x' hx}
namespace GlobalTheory.LieFrameCoord
theorem _root_.solution (a : R) (v : TanM x0 A) : tanMap g x0 x' hx (a • v) = g a • tanMap g x0 x' hx v :=
  tanM_ext (by rw [tv_tanMap, tv_smul, tv_smul, tv_tanMap, smT_liftEps])
end GlobalTheory.LieFrameCoord
