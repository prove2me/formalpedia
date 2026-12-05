-- Prove2me | solution 1 for GlobalTheory.T.tprod_cyclic_modulo_spanSomeFactor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:32:55.745354+00:00
-- url     : https://prove2.me/submissions/668f954c-4990-467c-a5c3-f458a4c78c96

import Mathlib
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodCyclicModuloSpanSomeFactor
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodCyclicModuloSpanSomeFactorStatement
import Theorems.hex_10.hex_78.Thm_GlobalTheory_HoweR_tprod_cyclic_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
theorem solution : ∀ (T : Type) [Fintype T] [DecidableEq T] (V : T → Type) [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)], ∀ (R S : T → ℕ) (a : ∀ w, Mat (R w) (S w) →ₗ[ℂ] Module.End ℂ (V w)) (C : ∀ w, Submodule ℂ (V w)) (v : ∀ w, V w), (∀ w, genSub (a w) {v w} ⊔ C w = ⊤) → ∀ N : Submodule ℂ (PiTensorProduct ℂ V), (∀ w, Stab (actAt w (a w)) N) → tensAny C ≤ N → PiTensorProduct.tprod ℂ v ∈ N → N = ⊤ := by
  first | exact @GlobalTheory.HoweR.tprod_cyclic_top | exact GlobalTheory.HoweR.tprod_cyclic_top | (intros; apply GlobalTheory.HoweR.tprod_cyclic_top <;> assumption)
