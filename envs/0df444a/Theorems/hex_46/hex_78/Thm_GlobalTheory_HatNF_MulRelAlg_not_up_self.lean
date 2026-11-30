-- Prove2me | Theorems.hex_46.hex_78.Thm_GlobalTheory_HatNF_MulRelAlg_not_up_self
-- name    : GlobalTheory.HatNF.MulRelAlg.not_up_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:58:15.877883+00:00
-- url     : https://prove2.me/theorems/4678c437-b0bf-5166-b3e1-f1e6602c1d86
-- title:
--   Mul Rel Alg: not up self
-- statement:
--   The Mul Rel Alg construction uses the not up self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConnectionMulRelOfEntryRelations.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConnectionMulRelOfEntryRelations.lean#L24-L29

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConnectionMulRelOfEntryRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MulRelAlg

theorem GlobalTheory.HatNF.MulRelAlg.not_up_self {P : M.Par} {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) (ρ : M.Ty P) : ¬ M.Up P l ρ ρ := by sorry
