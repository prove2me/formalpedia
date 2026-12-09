-- Prove2me | Theorems.hex_09.hex_59.Thm_GlobalTheory_HypPair_char_eq_one
-- name    : GlobalTheory.HypPair.char_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:41:39.072265+00:00
-- url     : https://prove2.me/theorems/09597880-72da-53f4-8d8b-91e792a1f832
-- title:
--   Hyp Pair: char eq one
-- statement:
--   The Hyp Pair construction uses the char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L89-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L89-L120

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Theorems.hex_8b.hex_f0.Thm_GlobalTheory_UnitaryCharacter_char_eq_one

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
variable {k E : Type} [Field k] [Field E] [Algebra k E] {c : E →ₐ[k] E}

theorem GlobalTheory.HypPair.char_eq_one (χ : UG c (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) E) →* ℂ)
    (hχ : ∀ p : UG c (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) E), (p : GL (Fin 2) E).val 1 0 = 0 → χ p = 1)
    (h : UG c (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) E)) : χ h = 1 := by sorry
