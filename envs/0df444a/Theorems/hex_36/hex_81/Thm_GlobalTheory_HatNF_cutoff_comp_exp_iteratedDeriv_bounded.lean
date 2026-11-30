-- Prove2me | Theorems.hex_36.hex_81.Thm_GlobalTheory_HatNF_cutoff_comp_exp_iteratedDeriv_bounded
-- name    : GlobalTheory.HatNF.cutoff_comp_exp_iteratedDeriv_bounded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:04:55.094519+00:00
-- url     : https://prove2.me/theorems/3681cd0e-0093-451e-82ce-4beac710ad91
-- title:
--   Hat NF: cutoff comp exp iterated Deriv bounded
-- statement:
--   The Hat NF construction uses the cutoff comp exp iterated Deriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CutoffCompExpIteratedDerivBounded.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CutoffCompExpIteratedDerivBounded.lean#L8-L40

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_94.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CutoffCompExpIteratedDerivBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology

theorem GlobalTheory.HatNF.cutoff_comp_exp_iteratedDeriv_bounded (χ : ℝ → ℝ) (hχ : C6.IsCut0 χ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |iteratedDeriv p (fun t => χ (Real.exp t)) t| ≤ C := by sorry
