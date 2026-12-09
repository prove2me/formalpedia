-- Prove2me | Theorems.hex_28.hex_2a.Thm_GlobalTheory_HypPair_symp_eq
-- name    : GlobalTheory.HypPair.symp_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:08:48.579885+00:00
-- url     : https://prove2.me/theorems/282ac689-8b30-5057-bc9b-6a8947dafeaf
-- title:
--   Hyp Pair: symp eq
-- statement:
--   The Hyp Pair construction uses the symp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L232-L238

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E} {δ : E}
omit [Invertible (2 : k)]

theorem GlobalTheory.HypPair.symp_eq (hq : IsQuad c δ) (x y : Matrix (Fin 2) (Fin 2) E) :
    symp c 1 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) E) (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) E) x y =
      trB c (x 0) (y 1) - trB c (y 0) (x 1) := by sorry
