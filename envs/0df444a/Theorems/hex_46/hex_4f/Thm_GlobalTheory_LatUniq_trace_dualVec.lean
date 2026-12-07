-- Prove2me | Theorems.hex_46.hex_4f.Thm_GlobalTheory_LatUniq_trace_dualVec
-- name    : GlobalTheory.LatUniq.trace_dualVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:12:48.075486+00:00
-- url     : https://prove2.me/theorems/464f8a13-82ef-58e1-a7bf-1d7cf25b6122
-- title:
--   Lat Uniq: trace dual Vec
-- statement:
--   The Lat Uniq construction uses the trace dual Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeTranslationInvariant.lean#L136-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeTranslationInvariant.lean#L136-L166

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoissonStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LatUniq
variable {F : Type} [Field F] [NumberField F] (κ : Type) [Fintype κ]

theorem GlobalTheory.LatUniq.trace_dualVec (a : F) (ha : a ≠ 0) (m : Fin (nn κ F) → ℤ) (l : Fin (nn κ F)) :
    Algebra.trace ℚ F (∑ i, (a * ((intBasis κ F l i : 𝓞 F) : F)) * dualVec κ a m i) = -(m l : ℚ) := by sorry
