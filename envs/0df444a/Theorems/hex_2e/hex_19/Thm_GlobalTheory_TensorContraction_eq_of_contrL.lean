-- Prove2me | Theorems.hex_2e.hex_19.Thm_GlobalTheory_TensorContraction_eq_of_contrL
-- name    : GlobalTheory.TensorContraction.eq_of_contrL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:09.443789+00:00
-- url     : https://prove2.me/theorems/2e198659-2d81-5e2d-957e-d2666e58cbf6
-- title:
--   Tensor Contraction: eq of contr L
-- statement:
--   The Tensor Contraction construction uses the eq of contr L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdUpdateSelf.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdUpdateSelf.lean#L73-L76

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_ac.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdUpdateSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory GlobalTheory.TensorContraction
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module ℂ (K i)]

theorem GlobalTheory.TensorContraction.eq_of_contrL (i : ι) (x y : ⨂[ℂ] j, K j) (h : ∀ φ : ∀ j, K j →ₗ[ℂ] ℂ, contrL φ i x = contrL φ i y) :
    x = y := by sorry
