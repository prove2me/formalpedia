-- Prove2me | solution 1 for P2M_GlobalTheory_HTSheaf_levPt___5d1fa8f86a30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:52.772002+00:00
-- url     : https://prove2.me/submissions/6148fe6d-6a4f-4e21-84d4-3aefd8e1782f

import Mathlib
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_PtNorm_isLocalRing_intO
import Theorems.hex_71.hex_77.Thm_GlobalTheory_PtNorm_top_le_preimage_iff
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct NNReal CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTLat GlobalTheory.LocM GlobalTheory.ChTor
open GlobalTheory.PtNorm (evz top_le_preimage_iff isLocalRing_intO)
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTSheaf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {p : ℕ} {C : SCF p}
  (P : PointsOfFlagModel.PtC Y C)
namespace GlobalTheory.HTSheaf
theorem _root_.solution (k : ℕ) (a : Dw.La) : (levPt P k a).left ≫ abVarι P = P.y ≫ (Y.oF.etaA a ^ (l.A / k)).left :=
  (isGrpPullback_abVarι P).1.lift_fst _ _ _
end GlobalTheory.HTSheaf
