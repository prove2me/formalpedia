-- Prove2me | solution 1 for GlobalTheory.OddFrame.coeff_unique_of_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:47:57.425374+00:00
-- url     : https://prove2.me/submissions/80245ffd-04e3-4af7-8da6-7c4cc4884864

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_c2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashQExpansionCoeffWidthTransform
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF



set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution {h : ℝ} {g : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hs : ∀ τ : ℍ, HasSum (fun m => c m • Function.Periodic.qParam h (τ : ℂ) ^ m) (g τ)) (m : ℕ) :
    c m = (qExpansion h g).coeff m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh hg hs).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction h g)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion h g).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hg.hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
end GlobalTheory.OddFrame
