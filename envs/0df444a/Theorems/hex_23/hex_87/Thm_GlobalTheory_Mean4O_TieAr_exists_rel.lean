-- Prove2me | Theorems.hex_23.hex_87.Thm_GlobalTheory_Mean4O_TieAr_exists_rel
-- name    : GlobalTheory.Mean4O.TieAr.exists_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:56:28.525702+00:00
-- url     : https://prove2.me/theorems/2387b396-00d0-5f7a-a299-2bb13689467d
-- title:
--   Tie Ar: exists rel
-- statement:
--   The Tie Ar construction uses the exists rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean#L394-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean#L394-L397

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

theorem GlobalTheory.Mean4O.TieAr.exists_rel {A : SlopeTestRemainingChoices Y} (h : TieAr A) {L : Y.ALB} (hs : Y.semipos L) (hn : Y.nefFib L) (c : Y.Comp) :
    ∃ (m : ArMod (dimY Y)) (H : HermLB m.p), H.SemiPos (dimY Y) ∧ NefFib H ∧ IsRelModel A c L m H := by sorry
