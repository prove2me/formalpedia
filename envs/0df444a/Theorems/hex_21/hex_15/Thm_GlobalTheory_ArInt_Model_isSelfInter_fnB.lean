-- Prove2me | Theorems.hex_21.hex_15.Thm_GlobalTheory_ArInt_Model_isSelfInter_fnB
-- name    : GlobalTheory.ArInt.Model.isSelfInter_fnB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:50:51.159601+00:00
-- url     : https://prove2.me/theorems/21156df9-0cba-5070-af73-906ce5aad96e
-- title:
--   Model: is Self Inter fn B
-- statement:
--   The Model construction uses the is Self Inter fn B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean#L356-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean#L356-L358

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}

theorem GlobalTheory.ArInt.Model.isSelfInter_fnB (u : ℝ) :
    (fnB (p := 𝟙 (Sp ℤ)) (fun _ _ => u) (fun _ => cInfAt_const u) fun _ _ _ _ _ _ _ => rfl).IsSelfInter (u / 2) := by sorry
