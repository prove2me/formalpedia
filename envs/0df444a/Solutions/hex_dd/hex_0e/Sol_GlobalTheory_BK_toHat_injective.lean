-- Prove2me | solution 1 for GlobalTheory.BK.toHat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:17.192808+00:00
-- url     : https://prove2.me/submissions/8d43b797-6f6b-4e49-a2fe-d46647de7dc8

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
import Theorems.hex_0d.hex_ce.Thm_GlobalTheory_BK_HatInj_LastMax_unique
import Theorems.hex_e1.hex_b4.Thm_GlobalTheory_BK_HatInj_lastMax_E_pow_mul
import Theorems.hex_72.hex_7d.Thm_GlobalTheory_BK_HatInj_exists_lastMax_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK
open HatInj
namespace GlobalTheory.BK
theorem _root_.solution (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e]
    [CompleteSpace K] : Function.Injective (toHat O K l e) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hdiv : ∀ m : ℕ, ∃ y : Rpi O K l e, (x : K⟦X⟧) = E K l e ^ m * y := by
    intro m
    have h1 := congrArg (AdicCompletion.evalₐ (Ideal.span {EIn l e (invL l (A O K))}) m) hx
    unfold toHat at h1
    generalize_proofs p1 p2 p3 p4 p5 p6 p7 at h1
    unfold SameJets.toCompl SameJets.jet at h1
    erw [AdicCompletion.evalₐ_liftRingHom, map_zero, RingHom.comp_apply] at h1
    have h2 := (map_eq_zero_iff _ (RingEquiv.injective _)).mp h1
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h2
    obtain ⟨y, hy⟩ := h2
    refine ⟨y, ?_⟩
    rw [← hy]
    simp [mul_comm]
  by_contra hx0
  have hx0' : (x : K⟦X⟧) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨d, hd⟩ := exists_lastMax_of_mem (l := l) (e := e) x.2 hx0'
  obtain ⟨y, hy⟩ := hdiv (d + 1)
  have hy0 : (y : K⟦X⟧) ≠ 0 := by
    intro h
    apply hx0'
    rw [hy, h, mul_zero]
  obtain ⟨d', hd'⟩ := exists_lastMax_of_mem (l := l) (e := e) y.2 hy0
  have h3 := lastMax_E_pow_mul (l := l) (e := e) hd' (d + 1)
  rw [← hy] at h3
  have h4 := hd.unique h3
  have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (NeZero.ne e)
  have h5 : d + 1 ≤ (d + 1) * e := Nat.le_mul_of_pos_right _ he
  omega
end GlobalTheory.BK
