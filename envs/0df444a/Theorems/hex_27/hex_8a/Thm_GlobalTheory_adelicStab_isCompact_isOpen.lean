-- Prove2me | Theorems.hex_27.hex_8a.Thm_GlobalTheory_adelicStab_isCompact_isOpen
-- name    : GlobalTheory.adelicStab_isCompact_isOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:31.883452+00:00
-- url     : https://prove2.me/theorems/278ac4c3-5ab4-5660-b9fe-e864b423515f
-- title:
--   Global Theory: adelic Stab is Compact is Open
-- statement:
--   The Global Theory construction uses the adelic Stab is Compact is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeStabiliserIsCompactIsOpen.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeStabiliserIsCompactIsOpen.lean#L10-L14

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.adelicStab_isCompact_isOpen :
    ∀ (I : AutInst), IsCompact I.Kset ∧ IsOpen I.Kset ∧ LocallyCompactSpace I.Gf ∧ T2Space I.Gf := by sorry
