-- Prove2me | Theorems.hex_11.hex_c1.Thm_GlobalTheory_LeviBlockRealization_leftTr_apply
-- name    : GlobalTheory.LeviBlockRealization.leftTr_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:42.602148+00:00
-- url     : https://prove2.me/theorems/11c12cb6-1e9a-5546-9399-eb55c5b30d98
-- title:
--   Levi Block Realization: left Tr apply
-- statement:
--   The Levi Block Realization construction uses the left Tr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockCentre.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockCentre.lean#L17-L17

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet Matrix
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviBlockRealization
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}

theorem GlobalTheory.LeviBlockRealization.leftTr_apply (h : GAd σ J) (f : GAd σ J → ℂ) (g : GAd σ J) : leftTr σ J h f g = f (h * g) := by sorry

attribute [defeq] GlobalTheory.LeviBlockRealization.leftTr_apply
