-- Prove2me | Theorems.hex_17.hex_aa.Thm_GlobalTheory_T_hasFlagDepthAtLeast_of_free_entries_vanish
-- name    : GlobalTheory.T.hasFlagDepthAtLeast_of_free_entries_vanish
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:38:35.045526+00:00
-- url     : https://prove2.me/theorems/17aafe0c-bad2-50d0-a755-84f45e8dee5a
-- title:
--   T: has Flag Depth At Least of free entries vanish
-- statement:
--   The T construction uses the has Flag Depth At Least of free entries vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanishStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanishStatement.lean#L7-L8

import Mathlib
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanishStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasFlagDepthAtLeast_of_free_entries_vanish : ∀ (k r : ℕ) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (d : ℕ), x ∈ Nset k r → (∀ β : Bk r, degB r β < d → cM k r β (Matrix.of.symm x) = 0) → Dep k r d (x - 1) := by sorry
