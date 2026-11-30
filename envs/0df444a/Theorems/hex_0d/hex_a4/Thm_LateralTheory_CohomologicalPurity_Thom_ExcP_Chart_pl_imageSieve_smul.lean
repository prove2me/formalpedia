-- Prove2me | Theorems.hex_0d.hex_a4.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_pl_imageSieve_smul
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.pl_imageSieve_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:09.648433+00:00
-- url     : https://prove2.me/theorems/0da498ba-35b5-50f0-b2b3-4906c6c4934a
-- title:
--   Chart: pl image Sieve smul
-- statement:
--   The Chart construction uses the pl image Sieve smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPLocPf.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPLocPf.lean#L16-L19

import Definitions.hex_72.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPfB
import Definitions.hex_1a.hex_cf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
variable {C : Type*} [Category C] {S : Type*} [Ring S] {F G : Cᵒᵖ ⥤ ModuleCat.{1} S} (φ : F ⟶ G) {X : C}

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.pl_imageSieve_smul (r : S) (s : G.obj (op X)) :
    Presheaf.imageSieve φ s ≤ Presheaf.imageSieve φ (r • s) := by sorry
