-- Prove2me | Theorems.hex_04.hex_e6.Thm_GlobalTheory_Mean4O_TieArOn_exists_family
-- name    : GlobalTheory.Mean4O.TieArOn.exists_family
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:56:25.599698+00:00
-- url     : https://prove2.me/theorems/04e67385-8db1-5009-883a-6ce32e82447e
-- title:
--   Tie Ar On: exists family
-- statement:
--   The Tie Ar On construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean#L374-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean#L374-L380

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {D : D7} {Y : ShimX D.what₂.Tau}

theorem GlobalTheory.Mean4O.TieArOn.exists_family {A : SlopeTestRemainingChoices Y} {S : Set Y.ALB} (h : TieArOn A S) {L : Y.ALB} (hL : L ∈ S) :
    ∃ (m : Y.Comp → ArMod (dimY Y)) (H : ∀ c, HermLB (m c).p), (Y.semipos L ↔ ∀ c, (H c).SemiPos (dimY Y)) ∧
      (Y.nefFib L ↔ ∀ c, NefFib (H c)) ∧ ∀ c, IsRelModel A c L (m c) (H c) := by sorry
