-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharExt.conv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:43:44.65635+00:00
-- url     : https://prove2.me/submissions/d1663f39-45aa-4f6a-a5f3-b3408ee1c701

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Theorems.hex_c7.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_sum_conv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}
namespace GlobalTheory.CompanionTheory.Ar.BT.CharExt
theorem _root_.solution {A : Subalgebra R (T → R)} (hc : ∀ f ∈ A, (fun z : T × T => f (z.1 * z.2)) ∈ prodSpan A)
    {l m : T → K} (hl : l ∈ dualOrder K A) (hm : m ∈ dualOrder K A) : conv l m ∈ dualOrder K A := by
  intro f hf
  have key : ∀ g ∈ prodSpan A, ∃ r : R, algebraMap R K r =
      ∑ x, ∑ y, l x * m y * algebraMap R K (g (x, y)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      obtain ⟨r, hr⟩ := hl a ha
      obtain ⟨s, hs⟩ := hm b hb
      refine ⟨r * s, ?_⟩
      rw [map_mul, hr, hs, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [map_mul]; ring
    | zero => exact ⟨0, by simp⟩
    | add g h _ _ hg hh =>
      obtain ⟨r, hr⟩ := hg
      obtain ⟨s, hs⟩ := hh
      refine ⟨r + s, ?_⟩
      simp [hr, hs, mul_add, Finset.sum_add_distrib]
    | smul c g _ hg =>
      obtain ⟨r, hr⟩ := hg
      refine ⟨c * r, ?_⟩
      simp only [map_mul, hr, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
  obtain ⟨r, hr⟩ := key _ (hc f hf)
  refine ⟨r, ?_⟩
  rw [hr, sum_conv_mul l m (fun t => algebraMap R K (f t))]
end GlobalTheory.CompanionTheory.Ar.BT.CharExt
