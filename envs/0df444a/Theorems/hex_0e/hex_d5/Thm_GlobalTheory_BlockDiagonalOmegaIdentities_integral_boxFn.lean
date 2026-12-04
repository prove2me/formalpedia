-- Prove2me | Theorems.hex_0e.hex_d5.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_integral_boxFn
-- name    : GlobalTheory.BlockDiagonalOmegaIdentities.integral_boxFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:45:42.380055+00:00
-- url     : https://prove2.me/theorems/0ed54a26-bfd0-5115-96c5-f94b6378f606
-- title:
--   Block Diagonal Omega Identities: integral box Fn
-- statement:
--   The Block Diagonal Omega Identities construction uses the integral box Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L107-L117

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
open GlobalTheory GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a d : ℕ} [MeasurableSpace (Matrix (Fin a) (Fin d) k)] [BorelSpace (Matrix (Fin a) (Fin d) k)]
  (μ : Measure (Matrix (Fin a) (Fin d) k)) [μ.IsAddHaarMeasure]

theorem GlobalTheory.BlockDiagonalOmegaIdentities.integral_boxFn (ϖ : kˣ) (C : Matrix (Fin a) (Fin d) k) (m : ℕ) :
    ∫ X, boxFn ϖ C (fun _ => m) X ∂μ = (μ.real (box ϖ 0 (fun _ => m)) : ℂ) := by sorry
