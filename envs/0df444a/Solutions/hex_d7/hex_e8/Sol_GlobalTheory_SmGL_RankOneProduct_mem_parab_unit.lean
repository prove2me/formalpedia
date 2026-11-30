-- Prove2me | solution 1 for GlobalTheory.SmGL.RankOneProduct.mem_parab_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:57:59.113383+00:00
-- url     : https://prove2.me/submissions/63ceefef-c86d-4640-9ccb-84fd65ed0c4b

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_6a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicInductionDetCharactersRankOneEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RankOneProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} [Fintype α] [LinearOrder α] {c : α → Type} [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype α]
  [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
namespace GlobalTheory.SmGL.RankOneProduct
theorem _root_.solution (g : (Σ i, c i) ≃ Unit) (x : GL Unit k) : x ∈ parab k g :=
  mem_parab.2 fun _ _ h => absurd h (lt_irrefl _)
end GlobalTheory.SmGL.RankOneProduct
