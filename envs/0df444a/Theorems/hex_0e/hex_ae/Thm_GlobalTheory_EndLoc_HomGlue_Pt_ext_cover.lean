-- Prove2me | Theorems.hex_0e.hex_ae.Thm_GlobalTheory_EndLoc_HomGlue_Pt_ext_cover
-- name    : GlobalTheory.EndLoc.HomGlue.Pt.ext_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:08:30.112029+00:00
-- url     : https://prove2.me/theorems/0eaea45a-4d30-528e-bb3b-d1b678ca9a40
-- title:
--   Pt: ext cover
-- statement:
--   The Pt construction uses the ext cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtCover.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtCover.lean#L20-L40

import Mathlib
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtCover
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomGlue

theorem GlobalTheory.EndLoc.HomGlue.Pt.ext_cover : ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [GrpObj B] (L : LB A.left) (M : LB B.left)
    (hL : L.IsLB) (hM : M.IsLB) (Z : Scheme.{0}) (𝒰 : Z.OpenCover) (y y' : HomGlue.Pt A B L M Z),
    (∀ i, y.map hL hM (𝒰.f i) = y'.map hL hM (𝒰.f i)) → y = y' := by sorry
