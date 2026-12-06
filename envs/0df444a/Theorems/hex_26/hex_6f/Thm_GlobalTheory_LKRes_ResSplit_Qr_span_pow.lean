-- Prove2me | Theorems.hex_26.hex_6f.Thm_GlobalTheory_LKRes_ResSplit_Qr_span_pow
-- name    : GlobalTheory.LKRes.ResSplit.Qr_span_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:47:21.353699+00:00
-- url     : https://prove2.me/theorems/266f4943-b4fd-5546-9c34-174cb865fee4
-- title:
--   Res Split: Qr span pow
-- statement:
--   The Res Split construction uses the Qr span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtensionBasis.lean#L28-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtensionBasis.lean#L28-L52

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_78.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit

theorem GlobalTheory.LKRes.ResSplit.Qr_span_pow (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r) (ζ : Qr p r)
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ r - 1)) (b : Qr p r) :
    ∃ d : Fin r → ℚ_[p], b = ∑ j : Fin r, d j • ζ ^ (j : ℕ) := by sorry
