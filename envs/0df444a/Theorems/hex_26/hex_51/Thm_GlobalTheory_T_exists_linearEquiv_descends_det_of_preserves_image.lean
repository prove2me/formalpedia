-- Prove2me | Theorems.hex_26.hex_51.Thm_GlobalTheory_T_exists_linearEquiv_descends_det_of_preserves_image
-- name    : GlobalTheory.T.exists_linearEquiv_descends_det_of_preserves_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:28:16.177688+00:00
-- url     : https://prove2.me/theorems/26514416-5442-4287-a406-31081b4a4598
-- title:
--   T: exists linear Equiv descends det of preserves image
-- statement:
--   The T construction uses the exists linear Equiv descends det of preserves image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinearEquivDescendsOfPreservesImageStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinearEquivDescendsOfPreservesImageStatement.lean#L5-L6

import Mathlib
import Definitions.hex_0b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImage
import Mathlib
import Definitions.hex_bd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_linearEquiv_descends_det_of_preserves_image : ∀ {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (f : K →+* ℂ) (u : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)), (∀ v : ι → K, ∃ v' : ι → K, u (fun i => f (v i)) = fun i => f (v' i)) → ∃ g : (ι → K) ≃ₗ[K] (ι → K), (∀ v, u (fun i => f (v i)) = fun i => f (g v i)) ∧ LinearMap.det (u : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = f (LinearMap.det (g : (ι → K) →ₗ[K] (ι → K))) := by sorry
