-- Prove2me | Theorems.hex_07.hex_1e.Thm_GlobalTheory_OrbDesc_NSum_sylvester
-- name    : GlobalTheory.OrbDesc.NSum.sylvester
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:37.369142+00:00
-- url     : https://prove2.me/theorems/071ed924-e043-5f06-906b-cc3d3ccbb514
-- title:
--   NSum: sylvester
-- statement:
--   The NSum construction uses the sylvester property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L184-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L184-L203

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}

theorem GlobalTheory.OrbDesc.NSum.sylvester (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (h : IsCoprime A.charpoly B.charpoly) (X : Matrix (Fin a) (Fin b) K) (hX : A * X = X * B) : X = 0 := by sorry
