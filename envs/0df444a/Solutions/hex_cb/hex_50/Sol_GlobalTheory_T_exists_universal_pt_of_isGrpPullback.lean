-- Prove2me | solution 1 for GlobalTheory.T.exists_universal_pt_of_isGrpPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:19.197326+00:00
-- url     : https://prove2.me/submissions/cb4e54f2-5b92-4e65-9424-a98e288d94c9

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRepUniversal
import Mathlib
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRepUniversalStatement
import Theorems.hex_06.hex_e9.Thm_GlobalTheory_EndLoc_HomGlue_localRep_universal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [GrpObj B] (L : LB A.left) (M : LB B.left) (hL : L.IsLB) (hM : M.IsLB) (V : Scheme.{0}) (j : V ⟶ S) [IsOpenImmersion j] (A' B' : Over V) [GrpObj A'] [GrpObj B'] (φA : A'.left ⟶ A.left) (φB : B'.left ⟶ B.left) (R : HomFixRep A' B' (L.pull φA) (M.pull φB)), IsGrpPullback A' A j φA → IsGrpPullback B' B j φB → ∃ y : HomGlue.Pt A B L M R.H, y.t = R.π ≫ j ∧ ∀ (Z : Scheme.{0}) (x : HomGlue.Pt A B L M Z) (b : Z ⟶ V), x.t = b ≫ j → ∃! c : Z ⟶ R.H, y.map hL hM c = x := by
  first | exact @GlobalTheory.EndLoc.HomGlue.localRep_universal | exact GlobalTheory.EndLoc.HomGlue.localRep_universal | (intros; apply GlobalTheory.EndLoc.HomGlue.localRep_universal; all_goals assumption)
end _root_.GlobalTheory.T
