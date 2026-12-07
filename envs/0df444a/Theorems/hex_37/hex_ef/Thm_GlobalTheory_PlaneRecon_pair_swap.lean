-- Prove2me | Theorems.hex_37.hex_ef.Thm_GlobalTheory_PlaneRecon_pair_swap
-- name    : GlobalTheory.PlaneRecon.pair_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:51:23.130729+00:00
-- url     : https://prove2.me/theorems/37ef1188-b496-53e8-ab04-38786b71a4cb
-- title:
--   Plane Recon: pair swap
-- statement:
--   The Plane Recon construction uses the pair swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementDetNonzero.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementDetNonzero.lean#L46-L55

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_56.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.PlaneRecon

theorem GlobalTheory.PlaneRecon.pair_swap {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (hJ : ∀ i j, σ (J j i) = -J i j) (v w : Fin n → E) :
    (w ⬝ᵥ J *ᵥ fun i => σ (v i)) = -σ (v ⬝ᵥ J *ᵥ fun i => σ (w i)) := by sorry
