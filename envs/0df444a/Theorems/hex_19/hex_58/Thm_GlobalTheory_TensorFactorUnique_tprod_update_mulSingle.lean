-- Prove2me | Theorems.hex_19.hex_58.Thm_GlobalTheory_TensorFactorUnique_tprod_update_mulSingle
-- name    : GlobalTheory.TensorFactorUnique.tprod_update_mulSingle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:55:12.548614+00:00
-- url     : https://prove2.me/theorems/1958d5d5-358b-554c-b12c-2ad4244b7bbe
-- title:
--   Tensor Factor Unique: tprod update mul Single
-- statement:
--   The Tensor Factor Unique construction uses the tprod update mul Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorProductDeterminesFactorClasses.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorProductDeterminesFactorClasses.lean#L58-L67

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContractMultilinearApply
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorProductDeterminesFactorClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorFactorUnique
open GlobalTheory.SmGL
variable {β : Type} [Fintype β] [DecidableEq β] {X : β → Type} [∀ a, AddCommGroup (X a)]
  [∀ a, Module ℂ (X a)]
variable {Γ : β → Type} [∀ a, Group (Γ a)]
omit [Fintype β]

theorem GlobalTheory.TensorFactorUnique.tprod_update_mulSingle (ρ : ∀ a, Representation ℂ (Γ a) (X a)) (x : ∀ a, X a) (j : β)
    (g : Γ j) (v : X j) :
    PiTensorProduct.tprod ℂ (Function.update x j (ρ j g v)) =
      piTensor ρ (Pi.mulSingle j g) (PiTensorProduct.tprod ℂ (Function.update x j v)) := by sorry
