-- Prove2me | solution 1 for GlobalTheory.Core.RkFamModel.someAt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:44:11.579803+00:00
-- url     : https://prove2.me/submissions/c18311f5-d7f4-4684-8c83-10f3407ef01e

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module
namespace GlobalTheory.Core.RkFamModel
theorem _root_.solution (F : Pts) {Q Q' : ℝ → ∀ D : D7, D.what₂.Word → Prop} (x₁ : ℝ)
    (hq : ∀ x, x₁ ≤ x → ∀ i u, Q x (F.D x i) u → Q' x (F.D x i) u) (h : F.SomeAt Q) : F.SomeAt Q' := by
  obtain ⟨x₀, h⟩ := h
  refine ⟨max x₀ x₁, fun x hx i₀ u₀ hu => ?_⟩
  obtain ⟨i, h1, h2, u, h3⟩ := h x (le_of_max_le_left hx) i₀ u₀ hu
  exact ⟨i, h1, h2, u, hq x (le_of_max_le_right hx) i u h3⟩
end GlobalTheory.Core.RkFamModel
