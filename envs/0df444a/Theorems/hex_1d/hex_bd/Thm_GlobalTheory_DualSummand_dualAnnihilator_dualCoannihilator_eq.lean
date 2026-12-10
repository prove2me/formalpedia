-- Prove2me | Theorems.hex_1d.hex_bd.Thm_GlobalTheory_DualSummand_dualAnnihilator_dualCoannihilator_eq
-- name    : GlobalTheory.DualSummand.dualAnnihilator_dualCoannihilator_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:42:53.433634+00:00
-- url     : https://prove2.me/theorems/1dbd7742-eb6f-50f1-bcef-7595e49e2651
-- title:
--   Dual Summand: dual Annihilator dual Coannihilator eq
-- statement:
--   The Dual Summand construction uses the dual Annihilator dual Coannihilator eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummandDualAnnihilatorReductionProjective.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummandDualAnnihilatorReductionProjective.lean#L41-L54

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummandDualAnnihilatorReductionProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualSummand
open Module Submodule
variable {R : Type} [CommRing R] {C : Type*} [AddCommGroup C] [Module R C]

theorem GlobalTheory.DualSummand.dualAnnihilator_dualCoannihilator_eq [Projective R C] {K N : Submodule R C}
    (h : IsCompl K N) : K.dualAnnihilator.dualCoannihilator = K := by sorry
