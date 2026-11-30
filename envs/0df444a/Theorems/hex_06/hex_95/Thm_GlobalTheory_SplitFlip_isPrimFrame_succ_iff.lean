-- Prove2me | Theorems.hex_06.hex_95.Thm_GlobalTheory_SplitFlip_isPrimFrame_succ_iff
-- name    : GlobalTheory.SplitFlip.isPrimFrame_succ_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:21.009325+00:00
-- url     : https://prove2.me/theorems/0695ca4a-787b-5130-9e45-b0267225ae40
-- title:
--   Split Flip: is Prim Frame succ iff
-- statement:
--   The Split Flip construction uses the is Prim Frame succ iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L79-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L79-L101

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable {n : ℕ}

theorem GlobalTheory.SplitFlip.isPrimFrame_succ_iff [Fintype D] {ϖ : kˣ} (hϖ : IsUnif ϖ) {Λ : Submodule 𝒪[k] (D → k)}
    (Y : Matrix (Fin (n + 1)) D k) :
    IsPrimFrame Λ Y ↔ IsPrimFrame Λ (Y.submatrix Fin.succ id) ∧ Y.row 0 ∈ Λ ∧
      ∀ c : Fin n → k, (∀ i, c i ∈ 𝒪[k]) → (ϖ : k)⁻¹ • (Y.row 0 + c ᵥ* Y.submatrix Fin.succ id) ∉ Λ := by sorry
