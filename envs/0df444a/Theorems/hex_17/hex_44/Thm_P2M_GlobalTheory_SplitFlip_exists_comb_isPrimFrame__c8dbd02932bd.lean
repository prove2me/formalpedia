-- Prove2me | Theorems.hex_17.hex_44.Thm_P2M_GlobalTheory_SplitFlip_exists_comb_isPrimFrame__c8dbd02932bd
-- name    : P2M_GlobalTheory_SplitFlip_exists_comb_isPrimFrame__c8dbd02932bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:17.478368+00:00
-- url     : https://prove2.me/theorems/17449bf9-fcbf-5c02-8730-43b6c8ac347d
-- title:
--   P2 M Global Theory Split Flip exists comb is Prim Frame  c8dbd02932bd: P2 M Global Theory Split Flip exists comb is Prim Frame  c8dbd02932bd
-- statement:
--   The P2 M Global Theory Split Flip exists comb is Prim Frame  c8dbd02932bd construction uses the P2 M Global Theory Split Flip exists comb is Prim Frame  c8dbd02932bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L169-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L169-L201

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
open Classical

theorem P2M_GlobalTheory_SplitFlip_exists_comb_isPrimFrame__c8dbd02932bd.{u} {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Fintype D] {ϖ : kˣ} (hϖ : IsUnif ϖ) (Λ : Submodule 𝒪[k] (D → k)) (n : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (m : ι → ℂ) (γ : ι → Matrix (Fin n) (Fin n) k) (j : ι → ℕ),
      (∀ i, (γ i).det = ((ϖ : k)⁻¹) ^ j i) ∧
      (∀ Y : Matrix (Fin n) D k, ∑ i, m i * (if γ i * Y ∈ matLat _ Λ then 1 else 0) =
        if IsPrimFrame Λ Y then 1 else 0) ∧
      ∀ x : ℂ, ∑ i, m i * x ^ j i = ∏ i ∈ Finset.range n, (1 - (resCard k : ℂ) ^ i * x) := by sorry

alias «GlobalTheory».«SplitFlip».«exists_comb_isPrimFrame».«» := P2M_GlobalTheory_SplitFlip_exists_comb_isPrimFrame__c8dbd02932bd
