-- Prove2me | solution 1 for ModelDimension.Alg.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:15:12.205826+00:00
-- url     : https://prove2.me/submissions/52b5adac-d83a-4436-894f-8e9613e16f31

import Mathlib
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete
import Theorems.hex_c1.hex_85.Thm_ModelDimension_Alg_exists_root_adic_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open ModelDimension ModelDimension.Alg
namespace ModelDimension.Alg
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (f : V[X]) (α e : V) (he : e ∈ IsLocalRing.maximalIdeal V)
    (h : f.eval α = (f.derivative.eval α) ^ 2 * e) : ∃ β, f.eval β = 0 ∧ e ∣ β - α := by
  set d := f.derivative.eval α with hd
  obtain ⟨k, hk⟩ := (f.map (C : V →+* V[X])).binomExpansion (C α) (C d * X)
  obtain ⟨y, hy, hq⟩ := exists_root_adic_complete _ e he k
  have h1 := congrArg (Polynomial.evalRingHom y) hk
  have hev : ∀ (p : V[X]) (z : V[X]), (evalRingHom y) ((p.map (C : V →+* V[X])).eval z) = p.eval (z.eval y) := by
    intro p z
    rw [eval_map, hom_eval₂]
    have : (evalRingHom y).comp (C : V →+* V[X]) = RingHom.id V := by ext; simp
    rw [this]
    rfl
  rw [derivative_map] at h1
  simp only [map_add, map_mul, map_pow, hev] at h1
  simp only [coe_evalRingHom, eval_C, eval_X, eval_add, eval_mul, ← hd] at h1
  refine ⟨α + d * y, ?_, ?_⟩
  · rw [h1, h]
    linear_combination d ^ 2 * hq
  · have hu : IsUnit (1 + y * k.eval y) := by
      have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(y * k.eval y))
        ((IsLocalRing.mem_maximalIdeal _).1 (Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hy)))
      simpa using this
    have : e ∣ y * (1 + y * k.eval y) := ⟨-1, by linear_combination hq⟩
    rw [add_sub_cancel_left]
    exact Dvd.dvd.mul_left ((hu.dvd_mul_right).1 this) d
end ModelDimension.Alg
