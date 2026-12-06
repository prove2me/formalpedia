-- Prove2me | solution 1 for GlobalTheory.T.intersection_number_scales_pic_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:49.688356+00:00
-- url     : https://prove2.me/submissions/0a3eeb11-1c29-495e-8bf9-537f03db434b

import Mathlib
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberScalesPicMultiple
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberScalesPicMultipleStatement
import Theorems.hex_be.hex_13.Thm_GlobalTheory_Selfsq_selfInter_of_cls_eq_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)], IsProjSurface k T → ∀ (L M : LB T) (hL : L.IsLB) (hM : M.IsLB) (n : ℕ), GlobalTheory.CechPic.cls M hM = n • GlobalTheory.CechPic.cls L hL → GlobalTheory.interNum k (structureModule T) ![M, M] = (n : ℤ) ^ 2 * GlobalTheory.interNum k (structureModule T) ![L, L] := by
  first | exact @GlobalTheory.Selfsq.selfInter_of_cls_eq_nsmul | exact GlobalTheory.Selfsq.selfInter_of_cls_eq_nsmul | (intros; apply GlobalTheory.Selfsq.selfInter_of_cls_eq_nsmul <;> assumption)
end _root_.GlobalTheory.T
