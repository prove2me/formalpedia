-- Prove2me | Theorems.hex_17.hex_e4.Thm_GlobalTheory_SBRestrict_continuous_ext
-- name    : GlobalTheory.SBRestrict.continuous_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:58:55.035717+00:00
-- url     : https://prove2.me/theorems/17e4e91c-df83-47a7-a448-94082a2aed2b
-- title:
--   SBRestrict: continuous ext
-- statement:
--   The SBRestrict construction uses the continuous ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L53-L58

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SBRestrict
variable {k : Type} [Field k] {Y Y' : Type}
variable [TopologicalSpace k]

theorem GlobalTheory.SBRestrict.continuous_ext [IsTopologicalRing k] (I : Set (Y × Y')) :
    Continuous (ext (k := k) I) := by sorry
