-- Prove2me | Theorems.hex_32.hex_dd.Thm_GlobalTheory_MaxIdealTensorPadic_eq_sigma_liftW
-- name    : GlobalTheory.MaxIdealTensorPadic.eq_sigma_liftW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:44.572497+00:00
-- url     : https://prove2.me/theorems/32dda9ca-6494-43c2-afbd-eeb60b587b19
-- title:
--   Max Ideal Tensor Padic: eq sigma lift W
-- statement:
--   The Max Ideal Tensor Padic construction uses the eq sigma lift W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSigmaLiftW.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSigmaLiftW.lean#L20-L36

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_93.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOverStatement
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxIdealTensorPadic
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.MaxIdealTensorPadic.eq_sigma_liftW (f : ℚ_[p] ⊗[ℚ] G.F →+* PadicAlgCl p)
    (hf : ∀ a : ℚ_[p], f (a ⊗ₜ 1) = algebraMap ℚ_[p] (PadicAlgCl p) a)
    (i : Fin G.m) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (h : ∀ x : G.F, f (1 ⊗ₜ x) = σ (G.emb i x)) (y : ℚ_[p] ⊗[ℚ] G.F) :
    f y = σ ((G.liftW i y : G.Fw i) : PadicAlgCl p) := by sorry
