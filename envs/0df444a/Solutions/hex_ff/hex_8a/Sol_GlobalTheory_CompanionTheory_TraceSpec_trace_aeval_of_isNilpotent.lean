-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_of_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:55.364231+00:00
-- url     : https://prove2.me/submissions/04b09c7d-c806-4d5c-a753-0633b2b64333

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
variable {C : Type*} [Field C] [IsAlgClosed C]
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module C V] [Module.Finite C V]
    (g : Module.End C V) (μ : C) (h : IsNilpotent (g - algebraMap C _ μ)) (p : C[X]) :
    LinearMap.trace C V (aeval g p) = (finrank C V : C) * p.eval μ := by
  have hk : ∀ k : ℕ, LinearMap.trace C V (g ^ k) = (finrank C V : C) * μ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ
        ((Commute.refl g).pow_left k) h
      rw [pow_succ, Module.End.mul_eq_comp, this, ih]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, eval_add]; ring
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, hk, eval_monomial, smul_eq_mul]; ring
end GlobalTheory.CompanionTheory.TraceSpec
