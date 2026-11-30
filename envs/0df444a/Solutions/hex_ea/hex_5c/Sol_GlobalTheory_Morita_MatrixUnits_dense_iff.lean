-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.dense_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:42.700832+00:00
-- url     : https://prove2.me/submissions/934e9330-f814-48f5-995f-024d6d0d89cb

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution {L : Submodule R N} (hL : U.IsStable L) (a : ι) :
    (∀ x : N, ∃ r ∈ nonZeroDivisors R, r • x ∈ L) ↔
      ∀ y : U.corner a, ∃ r ∈ nonZeroDivisors R, r • y ∈ U.cornerPart a L := by
  constructor
  · intro h y
    obtain ⟨r, hr, hx⟩ := h y
    exact ⟨r, hr, hx⟩
  · intro h x
    choose r hr hrx using fun i => h (U.toPi a x i)
    refine ⟨∏ i, r i, prod_mem fun i _ => hr i, U.mem_of_forall hL a fun i => ?_⟩
    rw [map_smul]
    have e : (∏ j, r j) = (∏ j ∈ Finset.univ.erase i, r j) * r i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [e, mul_smul]
    exact L.smul_mem _ (hrx i)
end GlobalTheory.Morita.MatrixUnits
