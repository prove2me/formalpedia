-- Prove2me | Theorems.hex_2c.hex_b3.Thm_GlobalTheory_TensorContraction_contrL_comp_mapFactor
-- name    : GlobalTheory.TensorContraction.contrL_comp_mapFactor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:20.765479+00:00
-- url     : https://prove2.me/theorems/2cb322cc-dbe2-5232-bce4-1e35be3c022f
-- title:
--   Tensor Contraction: contr L comp map Factor
-- statement:
--   The Tensor Contraction construction uses the contr L comp map Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdUpdateSelf.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdUpdateSelf.lean#L51-L56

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

theorem GlobalTheory.TensorContraction.contrL_comp_mapFactor (φ : ∀ j, K j →ₗ[ℂ] ℂ) (i : ι) (f : Module.End ℂ (K i)) :
    contrL φ i ∘ₗ intersection_update_fsHerm_neg_one i f = f ∘ₗ contrL φ i := by sorry
