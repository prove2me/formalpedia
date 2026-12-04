-- Prove2me | Theorems.hex_2f.hex_55.Thm_GlobalTheory_ProdReorder_commutes_multiProd_single
-- name    : GlobalTheory.ProdReorder.commutes_multiProd_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:29.721585+00:00
-- url     : https://prove2.me/theorems/2f55370b-8d78-5cbe-a492-c43e09477a7d
-- title:
--   Prod Reorder: commutes multi Prod single
-- statement:
--   The Prod Reorder construction uses the commutes multi Prod single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InducedProductCommutesFamilyProduct.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InducedProductCommutesFamilyProduct.lean#L17-L22

import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_4a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InducedProductCommutesFamilyProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ProdReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ProdReorder.commutes_multiProd_single {p : ℕ} (x : Irr k p) {dτ : Fin 1 → ℕ} (τ : ∀ a, Irr k (dτ a)) (hc : Commutes x (τ 0)) (N : ℕ) (e : (Σ a, Fin (dτ a)) ≃ Fin (dτ 0)) (h₁ : p + dτ 0 = N) (h₂ : dτ 0 + p = N) : Nonempty ((ind₂ (stdSum h₁) (extTensor x.π (multiProd e fun a => (τ a).π))).Equiv (ind₂ (stdSum h₂) (extTensor (multiProd e fun a => (τ a).π) x.π))) := by sorry
