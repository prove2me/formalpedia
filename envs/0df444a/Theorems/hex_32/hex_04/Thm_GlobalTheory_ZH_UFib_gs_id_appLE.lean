-- Prove2me | Theorems.hex_32.hex_04.Thm_GlobalTheory_ZH_UFib_gs_id_appLE
-- name    : GlobalTheory.ZH.UFib.gs_id_appLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:30:21.09429+00:00
-- url     : https://prove2.me/theorems/3204d7e5-9b69-531a-ab28-b6b9bdbc746c
-- title:
--   UFib: gs id app LE
-- statement:
--   The UFib construction uses the gs id app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAppEqOfHasWtZero.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAppEqOfHasWtZero.lean#L24-L28

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAppEqOfHasWtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib

theorem GlobalTheory.ZH.UFib.gs_id_appLE {X Z : Scheme.{0}} (r : Z ⟶ X) (U : X.Opens) (h : ⊤ ≤ r ⁻¹ᵁ U) (z : Z) (f : Γ(X, U)) :
    gs (𝟙 Z) z ⊤ ((r.appLE U ⊤ h).hom f) = gs r z U f := by sorry
