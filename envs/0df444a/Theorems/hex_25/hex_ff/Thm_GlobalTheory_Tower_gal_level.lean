-- Prove2me | Theorems.hex_25.hex_ff.Thm_GlobalTheory_Tower_gal_level
-- name    : GlobalTheory.Tower.gal_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:46.542959+00:00
-- url     : https://prove2.me/theorems/25ffc66a-89bb-54b6-8053-762c566a6e06
-- title:
--   Tower: gal level
-- statement:
--   The Tower construction uses the gal level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerGaloisActionPreservesGammaLevel.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerGaloisActionPreservesGammaLevel.lean#L8-L26

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_44.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisActionPreservesGammaLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory

theorem GlobalTheory.Tower.gal_level {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (M : ℕ)
    (s : Ω ≃ₐ[ℚ] Ω) (f : X.K) (hM : 0 < M) (hf : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) f = f) :
    ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (X.gal s f) = X.gal s f := by sorry
