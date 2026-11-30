-- Prove2me | Theorems.hex_1e.hex_d6.Thm_GlobalTheory_FlagHook_KapFormula_kap_formula
-- name    : GlobalTheory.FlagHook.KapFormula.kap_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:13.729487+00:00
-- url     : https://prove2.me/theorems/1ed62081-256a-4db3-b97d-d976f4789481
-- title:
--   Kap Formula: kap formula
-- statement:
--   The Kap Formula construction uses the kap formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L115-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L115-L174

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula

theorem GlobalTheory.FlagHook.KapFormula.kap_formula : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (u : ι → Fin N → ℝ) (Q : ι → ℕ → MvPolynomial (ι × Fin N) ℝ), (∀ τ a b, a ≠ b → u τ a ≠ u τ b) → IsDecomp u Q → ∀ (τ τ' : ι) (i : Fin N) (k : ℕ), 1 ≤ k → k ≤ N → kap u k (X (τ', i) ^ (k - 1)) (Q τ k) = if τ' = τ then -(eval (u τ) ((pderiv i)^[k - 1] (hookR N k)) / eval (u τ) (detE (rho N))) else -(eval (u τ) (hookR N k) / eval (u τ) (detE (rho N)) * (eval (u τ') ((pderiv i)^[k - 1] (detE (rho N))) / eval (u τ') (detE (rho N)))) := by sorry
