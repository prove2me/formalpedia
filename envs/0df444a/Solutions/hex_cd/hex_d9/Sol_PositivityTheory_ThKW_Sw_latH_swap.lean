-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.latH_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:16.39654+00:00
-- url     : https://prove2.me/submissions/9d9b2bb4-8857-440a-9693-11663b7d5024

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_a7.hex_31.Thm_PositivityTheory_ThKW_Sw_hRat_tr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution (h : LatH σ JS JT ξ₀) : LatH σ JT' JS' ξ₀ := by
  obtain ⟨Λ, h1, h2⟩ := h
  let t : Matrix (Fin nT) (Fin nS) E ≃ₗ[𝓞 E] Matrix (Fin nS) (Fin nT) E := Matrix.transposeLinearEquiv _ _ _ _
  have hm : ∀ M, M ∈ Λ.map t.toLinearMap ↔ Mᵀ ∈ Λ := fun M =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hx => ⟨Mᵀ, hx, rfl⟩⟩
  refine ⟨Λ.map t.toLinearMap, ⟨h1.fg.map _, fun M => ?_⟩, fun M => ?_⟩
  · obtain ⟨N, hN, hM⟩ := h1.den Mᵀ
    exact ⟨N, hN, (hm _).2 hM⟩
  · rw [hm, h2]
    constructor
    · intro H M' hM'
      have := H M'ᵀ ((hm _).1 hM')
      rwa [← hRat_tr σ hS hT] at this
    · intro H M' hM'
      have := H M'ᵀ ((hm _).2 hM')
      rwa [← Matrix.transpose_transpose M, hRat_tr σ hS hT] at this
end PositivityTheory.ThKW.Sw
