-- Prove2me | Theorems.hex_46.hex_2f.Thm_GlobalTheory_SplitPairNondegF_detect_conj_half
-- name    : GlobalTheory.SplitPairNondegF.detect_conj_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:00.551175+00:00
-- url     : https://prove2.me/theorems/462f519d-a1b5-5d83-ae30-716b9e8a5106
-- title:
--   Split Pair Nondeg F: detect conj half
-- statement:
--   The Split Pair Nondeg F construction uses the detect conj half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean#L101-L109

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

theorem GlobalTheory.SplitPairNondegF.detect_conj_half : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), (∀ x, σ (σ x) = x) → ∀ (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (nS nT : ℕ)
    (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ → ∀ e, IsSplitIdemF σ e →
      ∀ y : WOF F E nS nT, (∀ i j, cAF σ e * y i j = y i j) → y ≠ 0 →
        ∃ g : WOF F E nS nT, (∀ i j, e * g i j = g i j) ∧
          ψ (symplOHF σ JS JT ξ₀ g y - symplOHF σ JS JT ξ₀ y g) ≠ 1 := by sorry
