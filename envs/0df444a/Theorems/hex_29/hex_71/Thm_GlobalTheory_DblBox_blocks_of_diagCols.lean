-- Prove2me | Theorems.hex_29.hex_71.Thm_GlobalTheory_DblBox_blocks_of_diagCols
-- name    : GlobalTheory.DblBox.blocks_of_diagCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:07:48.403114+00:00
-- url     : https://prove2.me/theorems/2971a351-31cd-5173-9c10-b43e229b3673
-- title:
--   Dbl Box: blocks of diag Cols
-- statement:
--   The Dbl Box construction uses the blocks of diag Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlocksOfDiagCols.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlocksOfDiagCols.lean#L56-L62

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Definitions.hex_4d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeLocalChartStatement
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlocksOfDiagCols
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.DblBox
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem GlobalTheory.DblBox.blocks_of_diagCols {A : Type} [CommRing A] {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A}
    {t : Matrix (Fin n) (Fin n) A}
    (h : (P * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) A) : Matrix (Fin n ⊕ Fin n) (Fin n) A) =
      (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) A) * t) :
    P.toBlocks₁₁ + P.toBlocks₁₂ = t ∧ P.toBlocks₂₁ + P.toBlocks₂₂ = t := by sorry
