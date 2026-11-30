-- Prove2me | Theorems.hex_39.hex_f4.Thm_GlobalTheory_FinGL_Mir_edgeSum_congr
-- name    : GlobalTheory.FinGL.Mir.edgeSum_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:14:20.021038+00:00
-- url     : https://prove2.me/theorems/39f43507-e5b0-5bd2-bda2-3fe2ad5b6899
-- title:
--   Mir: edge Sum congr
-- statement:
--   The Mir construction uses the edge Sum congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L284-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L284-L295

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
omit [Fintype F]

theorem GlobalTheory.FinGL.Mir.edgeSum_congr (Ed Ed' : Fin n → Fin n → Prop) [DecidableRel Ed] [DecidableRel Ed'] (σ : Equiv.Perm (Fin n))
    {x y : GL (Fin n) F}
    (h : ∀ i j, (Ed i j ∧ Ed' (σ i) (σ j) ∧
        (x : Matrix (Fin n) (Fin n) F) i j = (y : Matrix (Fin n) (Fin n) F) (σ i) (σ j)) ∨ (¬ Ed i j ∧ ¬ Ed' (σ i) (σ j)) ∨
      ((x : Matrix (Fin n) (Fin n) F) i j = 0 ∧ (y : Matrix (Fin n) (Fin n) F) (σ i) (σ j) = 0)) :
    edgeSum Ed x = edgeSum Ed' y := by sorry
