-- Prove2me | Theorems.hex_1a.hex_ac.Thm_PositivityTheory_SiegelWeilFormula_KLI_weight_factor_levi_unipotent
-- name    : PositivityTheory.SiegelWeilFormula.KLI.weight_factor_levi_unipotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:08.084456+00:00
-- url     : https://prove2.me/theorems/1aacb8ee-4ad0-5abe-95b9-b5a5969428ec
-- title:
--   KLI: weight factor levi unipotent
-- statement:
--   The KLI construction uses the weight factor levi unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L175-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L175-L184

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KLI.weight_factor_levi_unipotent (p q : ℕ) (e : ℤ) (a b : Matrix (Fin n) (Fin n) ℂ) (ha : IsUnit a.det) (hb : bᴴ = b) :
    F0 (n := n) p q e (mG a * nG b) = a.det ^ e * (star a.det) ^ ((p : ℤ) + q - e) := by sorry
