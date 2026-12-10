-- Prove2me | Theorems.hex_45.hex_b4.Thm_GlobalTheory_ChernReg_iteratedDeriv_comp_derivs
-- name    : GlobalTheory.ChernReg.iteratedDeriv_comp_derivs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:05:11.215428+00:00
-- url     : https://prove2.me/theorems/45b43605-51fa-579e-b5c7-96b78042fdfb
-- title:
--   Chern Reg: iterated Deriv comp derivs
-- statement:
--   The Chern Reg construction uses the iterated Deriv comp derivs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L89-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L89-L132

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}
variable {U : Set (V d)} {b : V d → Matrix (Fin d) (Fin d) ℂ} {z ξ : V d} {u : ℝ → V d}

theorem GlobalTheory.ChernReg.iteratedDeriv_comp_derivs (hU : IsOpen U)
    (hJ : ∀ n, ContDiffOn ℝ ∞ (jet b n) (U ×ˢ (Set.univ : Set (V d)))) (hz : z ∈ U)
    (hu : ContDiffAt ℝ ∞ u 0) (hu0 : ∀ n, iteratedDeriv n u 0 = jet b n (z, ξ)) (n : ℕ) :
    ∀ (m : ℕ) (W : Set (Fin (m + 1) → V d)) (G : (Fin (m + 1) → V d) → V d), IsOpen W →
      DifferentiableOn ℂ G W → (fun i : Fin (m + 1) => jet b i (z, ξ)) ∈ W →
      iteratedDeriv n (fun t => G (fun i : Fin (m + 1) => iteratedDeriv i u t)) 0 =
        (holSpray b)^[n] (fun q => G (fun i : Fin (m + 1) => jet b i q)) (z, ξ) := by sorry
