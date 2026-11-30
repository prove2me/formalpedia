-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_vfOp_tupleOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:07:51.80853+00:00
-- url     : https://prove2.me/submissions/f724d512-02c3-413a-9b34-0c1acdc4ff1e

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_74.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_add
import Theorems.hex_c2.hex_ae.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_add
import Theorems.hex_b8.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_add_coeff
import Theorems.hex_b2.hex_63.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_raiseCoeff
import Theorems.hex_74.hex_94.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_raiseCoeff_of_lt
import Theorems.hex_2f.hex_e0.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_raiseCoeff
import Theorems.hex_66.hex_76.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_fderiv_apply
import Theorems.hex_8a.hex_ed.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_shiftCoeff
import Theorems.hex_ec.hex_5e.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_shiftCoeff
import Theorems.hex_70.hex_2c.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_shiftCoeff
import Theorems.hex_72.hex_97.Thm_GroundTheory_Automorphic_Sobolev_vfOp_tupleOp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set 𝔼} {c : 𝔼 → 𝔼} (hc : AnalyticOnNhd ℝ c Ω) {m : ℕ}
    {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ} (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) :
    ∃ a' : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ, (∀ k J, AnalyticOnNhd ℝ (a' k J) Ω) ∧
      (∀ x ξ : 𝔼, tupleSymbol (m + 1) a' x ξ =
        (∑ j, ((c x j : ℝ) : ℂ) * ((ξ j : ℝ) : ℂ)) * tupleSymbol m a x ξ) ∧
      ∀ u : 𝔼 → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ Ω, vfOp c (tupleOp m a u) x = tupleOp (m + 1) a' u x := by
  refine ⟨vfCoeff c m a, ?_, ?_, ?_⟩
  · intro k J
    exact analyticOnNhd_add_coeff
      (analyticOnNhd_raiseCoeff m fun k J => analyticOnNhd_fderiv_apply (ha k J) hc)
      (analyticOnNhd_shiftCoeff hc m ha) k J
  · intro x ξ
    rw [vfCoeff, tupleSymbol_add, tupleSymbol_raiseCoeff_of_lt (Nat.lt_succ_self m),
      tupleSymbol_shiftCoeff, zero_add]
  · intro u hu x hx
    rw [vfOp_tupleOp_eq ha hu hx, vfCoeff, tupleOp_add, tupleOp_raiseCoeff (Nat.le_succ m),
      tupleOp_shiftCoeff]
    have e2 : ∀ k ∈ range (m + 1), (∑ j : Fin n, ∑ J : Fin k → Fin n,
        ((c x j : ℝ) : ℂ) * a k J x * pdT (Fin.cons j J) u x) =
        ∑ J : Fin k → Fin n, a k J x * ∑ j : Fin n, ((c x j : ℝ) : ℂ) * pdT (Fin.cons j J) u x := by
      intro k _
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl e2, tupleOp, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
end GroundTheory.Automorphic.Sobolev
