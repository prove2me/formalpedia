-- Prove2me | Theorems.hex_05.hex_35.Thm_GlobalTheory_T_twist_place_under_not_dvd_differentIdeal
-- name    : GlobalTheory.T.twist_place_under_not_dvd_differentIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:56:31.119623+00:00
-- url     : https://prove2.me/theorems/05356d88-bac1-5929-9824-fc413c8081d3
-- title:
--   T: twist place under not dvd different Ideal
-- statement:
--   The T construction uses the twist place under not dvd different Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistPlaceUnderNotDvdDifferentIdealStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistPlaceUnderNotDvdDifferentIdealStatement.lean#L10-L11

import Mathlib
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlaceUnderNotDvdDifferentIdeal
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_af.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlaceUnderNotDvdDifferentIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twist_place_under_not_dvd_differentIdeal : ∀ {D : D7} {T : Type} (Lc : LevCh D T) (μ₀ : T), Lc.Is μ₀ → ∀ (t : T), ∀ PP ∈ Lc.Q t, ¬ (PP.under (𝓞 D.host.F)).asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F) := by sorry
