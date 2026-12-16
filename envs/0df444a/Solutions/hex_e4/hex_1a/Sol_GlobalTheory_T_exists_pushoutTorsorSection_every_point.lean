-- Prove2me | solution 1 for GlobalTheory.T.exists_pushoutTorsorSection_every_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:30:28.482236+00:00
-- url     : https://prove2.me/submissions/8c89ee8f-cd74-40f6-a1f3-0f897c06fd9b

import Mathlib
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutTorsorSectionEveryPoint
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_ea.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutTorsorSectionEveryPointStatement
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_PtExt_PushSec_exists_isSec
import Theorems.hex_a0.hex_54.Thm_GlobalTheory_ZH_GlobalGen_exists_isSec
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (n : ℕ), HasRoots A n → ∀ b : Fn0 A, IsTorsChar n b → ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), ∃ s : RootFn A D, IsSec n b x s := by
  first | exact @GlobalTheory.PtExt.PushSec.exists_isSec | exact GlobalTheory.PtExt.PushSec.exists_isSec | (intros; apply GlobalTheory.PtExt.PushSec.exists_isSec <;> assumption)
end _root_.GlobalTheory.T
