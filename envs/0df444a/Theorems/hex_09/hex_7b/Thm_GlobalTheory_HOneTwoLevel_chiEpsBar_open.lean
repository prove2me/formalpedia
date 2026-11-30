-- Prove2me | Theorems.hex_09.hex_7b.Thm_GlobalTheory_HOneTwoLevel_chiEpsBar_open
-- name    : GlobalTheory.HOneTwoLevel.chiEpsBar_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:22.036221+00:00
-- url     : https://prove2.me/theorems/097bad9f-1a1c-594b-ab5c-1b701cddf11c
-- title:
--   HOne Two Level: chi Eps Bar open
-- statement:
--   The HOne Two Level construction uses the chi Eps Bar open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H1H2LocalDuality.lean#L61-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H1H2LocalDuality.lean#L61-L107

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.HOneTwoLevel.chiEpsBar_open (N : NData R H what₂) (i : N.Loc) (e : ℤ) :
    IsOpen ((Formalism.MainNotions.SumRepresentations.At.chiEpsBar N i e).ker : Set (G H.E N.Om)) := by sorry
