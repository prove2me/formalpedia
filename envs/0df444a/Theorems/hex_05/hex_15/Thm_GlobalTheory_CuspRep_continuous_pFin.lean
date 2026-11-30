-- Prove2me | Theorems.hex_05.hex_15.Thm_GlobalTheory_CuspRep_continuous_pFin
-- name    : GlobalTheory.CuspRep.continuous_pFin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:41:53.557157+00:00
-- url     : https://prove2.me/theorems/0515d3e8-435d-5f5b-a41b-d9b3e0eb0833
-- title:
--   Cusp Rep: continuous p Fin
-- statement:
--   The Cusp Rep construction uses the continuous p Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLContinuous.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLContinuous.lean#L19-L19

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Topology
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.continuous_pFin : Continuous (pFin E) := by sorry
