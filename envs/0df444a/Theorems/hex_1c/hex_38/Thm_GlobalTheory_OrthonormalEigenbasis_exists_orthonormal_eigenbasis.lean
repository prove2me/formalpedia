-- Prove2me | Theorems.hex_1c.hex_38.Thm_GlobalTheory_OrthonormalEigenbasis_exists_orthonormal_eigenbasis
-- name    : GlobalTheory.OrthonormalEigenbasis.exists_orthonormal_eigenbasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:49.467406+00:00
-- url     : https://prove2.me/theorems/1c386460-90a4-5f9c-8a68-0d8813938a78
-- title:
--   Orthonormal Eigenbasis: exists orthonormal eigenbasis
-- statement:
--   The Orthonormal Eigenbasis construction uses the exists orthonormal eigenbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrthonormalEigenbasis.lean#L76-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrthonormalEigenbasis.lean#L76-L111

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_e3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalEigenbasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module.End
open GlobalTheory GlobalTheory.OrthonormalEigenbasis
open GlobalTheory.UnitaryTheta

theorem GlobalTheory.OrthonormalEigenbasis.exists_orthonormal_eigenbasis {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Sesq V) (hH : IsPosHerm H) (a : V →ₗ[ℂ] V) (ha : ∀ z w, H (a z) (a w) = H z w) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) ℂ V) (l : Fin n → ℂ),
      (∀ i j, H (e i) (e j) = if i = j then (1 : ℂ) else 0) ∧ ∀ i, ‖l i‖ = 1 ∧ a (e i) = l i • e i := by sorry
