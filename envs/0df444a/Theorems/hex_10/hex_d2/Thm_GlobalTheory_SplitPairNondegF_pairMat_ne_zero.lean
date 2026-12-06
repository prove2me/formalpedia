-- Prove2me | Theorems.hex_10.hex_d2.Thm_GlobalTheory_SplitPairNondegF_pairMat_ne_zero
-- name    : GlobalTheory.SplitPairNondegF.pairMat_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:01.896764+00:00
-- url     : https://prove2.me/theorems/10d26d49-6ab7-512a-9fd1-93769b600971
-- title:
--   Split Pair Nondeg F: pair Mat ne zero
-- statement:
--   The Split Pair Nondeg F construction uses the pair Mat ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean#L44-L62

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_de.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceMul
import Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigmaSigmaOfCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitPairNondegF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}

theorem GlobalTheory.SplitPairNondegF.pairMat_ne_zero (hσ : ∀ x, σ (σ x) = x) (hS : IsHermND σ JS) (hT : IsHermND σ JT) {y : WOF F E nS nT}
    (hy : y ≠ 0) : pairMat σ JS JT y ≠ 0 := by sorry
