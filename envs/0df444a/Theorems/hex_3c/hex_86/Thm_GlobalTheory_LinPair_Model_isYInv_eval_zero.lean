-- Prove2me | Theorems.hex_3c.hex_86.Thm_GlobalTheory_LinPair_Model_isYInv_eval_zero
-- name    : GlobalTheory.LinPair.Model.isYInv_eval_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:10.186645+00:00
-- url     : https://prove2.me/theorems/3c8627ea-4f8d-5ff4-b9ca-b355b4275eb6
-- title:
--   Model: is YInv eval zero
-- statement:
--   The Model construction uses the is YInv eval zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L64-L67

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E}
  {α β ν κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ]
  [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k] [TopologicalSpace E] [IsModuleTopology k E]
  {ψ : AddChar k ℂ} {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E} {d : Darboux (symp c ξ JA JB) κ} {χ : Eˣ →* Circle}
  {Cy : Matrix β ν E} {om : UG c JA × UG c JB →* Module.End ℂ ((κ → k) → ℂ)} {l : ((κ → k) → ℂ) →ₗ[ℂ] ℂ}
omit [IsTopologicalRing k] [LocallyCompactSpace k] [TopologicalSpace E] [IsModuleTopology k E] [DecidableEq α]
  [DecidableEq β] [DecidableEq ν]

theorem GlobalTheory.LinPair.Model.isYInv_eval_zero (hd : ∀ z : Matrix α ν E, (d.e (z * Cyᵀ)).1 = 0) :
    IsYInv c ψ d Cy (LinearMap.proj (0 : κ → k)) := by sorry
