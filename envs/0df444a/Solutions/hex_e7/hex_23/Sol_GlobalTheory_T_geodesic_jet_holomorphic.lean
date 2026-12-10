-- Prove2me | solution 1 for GlobalTheory.T.geodesic_jet_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:24.75769+00:00
-- url     : https://prove2.me/submissions/ea6cc33b-7151-4b60-9c5d-da8ac24b42e8

import Mathlib
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_90.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphicStatement
import Theorems.hex_49.hex_13.Thm_GlobalTheory_ChernReg_iteratedDeriv_comp_eq_iterate_holSpray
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ) (g : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d), IsOpen U → (∀ n, ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b n) (U ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d)))) → DifferentiableOn ℂ g U → ∀ z ∈ U, ∀ (ξ : ReciprocityTheory.L2DbarEstimates.V d) (u : ℝ → ReciprocityTheory.L2DbarEstimates.V d), ContDiffAt ℝ ∞ u 0 → (∀ n, iteratedDeriv n u 0 = GlobalTheory.ChernReg.jet b n (z, ξ)) → ∀ (n : ℕ), iteratedDeriv n (g ∘ u) 0 = (GlobalTheory.ChernReg.holSpray b)^[n] (g ∘ Prod.fst) (z, ξ) := by
  first | exact @GlobalTheory.ChernReg.iteratedDeriv_comp_eq_iterate_holSpray | exact GlobalTheory.ChernReg.iteratedDeriv_comp_eq_iterate_holSpray | (intros; apply GlobalTheory.ChernReg.iteratedDeriv_comp_eq_iterate_holSpray <;> assumption)
end _root_.GlobalTheory.T
