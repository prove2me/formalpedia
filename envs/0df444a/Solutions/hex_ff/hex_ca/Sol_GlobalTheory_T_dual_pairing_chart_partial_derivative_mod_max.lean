-- Prove2me | solution 1 for GlobalTheory.T.dual_pairing_chart_partial_derivative_mod_max
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:20:16.711778+00:00
-- url     : https://prove2.me/submissions/3f55463b-6c7c-4f53-9894-bf8ac26bf7b8

import Mathlib
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPairingChartPartialDerivativeModMax
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPairingChartPartialDerivativeModMaxStatement
import Theorems.hex_d1.hex_58.Thm_P2M_GlobalTheory_PairingEv_pairing_ev__sub_mem_a510195aaf94

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (m : Ideal O), (p : O) ∈ m → ∀ (u : Fin d → O) (φ : G.dual.A n), (∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m) → ∀ (ψ : G.A n →ₗ[O] O) (H : MvPowerSeries (Fin d ⊕ Fin d) O), LinearMap.mul' O O (TensorProduct.map ψ φ.ofConv (c.ev₂ n H)) - ψ (c.ev n (∑ i, u i • atZero (pderiv O (Sum.inr i) H))) ∈ m := by
  first | exact @GlobalTheory.PairingEv.pairing_ev₂_sub_mem | exact GlobalTheory.PairingEv.pairing_ev₂_sub_mem | (intros; apply GlobalTheory.PairingEv.pairing_ev₂_sub_mem <;> assumption)
