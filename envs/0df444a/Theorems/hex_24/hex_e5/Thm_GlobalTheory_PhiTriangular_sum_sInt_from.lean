-- Prove2me | Theorems.hex_24.hex_e5.Thm_GlobalTheory_PhiTriangular_sum_sInt_from
-- name    : GlobalTheory.PhiTriangular.sum_sInt_from
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:24:04.618214+00:00
-- url     : https://prove2.me/theorems/24e563c8-9642-4bb9-926a-18faea48f935
-- title:
--   Phi Triangular: sum s Int from
-- statement:
--   The Phi Triangular construction uses the sum s Int from property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdPartialZpow.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdPartialZpow.lean#L9-L25

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_3e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFinEqSumCastLEOfVanish
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S GlobalTheory.Dec
open GlobalTheory GlobalTheory.PhiTriangular

theorem GlobalTheory.PhiTriangular.sum_sInt_from {n : ℕ} (lam : Fin n → ℝ) (l : Fin n) :
    ∑ i : Fin n, (if l ≤ i then sInt lam i else 0) = muInt lam l := by sorry
