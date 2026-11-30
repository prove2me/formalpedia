-- Prove2me | Theorems.hex_11.hex_5c.Thm_GlobalTheory_FockAlg_FinHarm_mem_lowDeg_self
-- name    : GlobalTheory.FockAlg.FinHarm.mem_lowDeg_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:25.620317+00:00
-- url     : https://prove2.me/theorems/115cceb9-55e1-53b0-924a-b81564cd7134
-- title:
--   Fin Harm: mem low Deg self
-- statement:
--   The Fin Harm construction uses the mem low Deg self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean#L21-L30

import Mathlib
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.FinHarm
variable {σ : Type}

theorem GlobalTheory.FockAlg.FinHarm.mem_lowDeg_self (P : MvPolynomial σ ℂ) : P ∈ lowDeg σ P.totalDegree := by sorry
