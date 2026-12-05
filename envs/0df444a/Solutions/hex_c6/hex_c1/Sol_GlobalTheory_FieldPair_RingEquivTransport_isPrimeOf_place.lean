-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.isPrimeOf_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:35.830869+00:00
-- url     : https://prove2.me/submissions/98e45846-b7ea-4d1d-b30f-c11ff682102c

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_a5.hex_d4.Thm_GlobalTheory_FieldPair_RingEquivTransport_apply_mem_place
import Theorems.hex_06.hex_b7.Thm_GlobalTheory_FieldPair_RingEquivTransport_contains_place
import Theorems.hex_97.hex_b4.Thm_GlobalTheory_FieldPair_RingEquivTransport_mem_place
import Theorems.hex_47.hex_8e.Thm_GlobalTheory_FieldPair_RingEquivTransport_ord_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
theorem solution (E : Place c) (R : Subring K) :
    (place e he E).IsPrimeOf (R.map e.toRingHom) ↔ E.IsPrimeOf R := by
  refine and_congr (contains_place e he E R) ⟨fun h f hf => ?_, fun h f' hf' => ?_⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hb0, hord, hfb⟩ :=
      h (e f) ((apply_mem_place e he E f).2 hf)
    refine ⟨a, ha, b, hb, fun h0 => hb0 (by simp [h0]), ?_, ?_⟩
    · rw [← ord_place e he E]
      exact hord
    · apply e.injective
      rw [map_mul]
      exact hfb
  · obtain ⟨a, ha, b, hb, hb0, hord, hfb⟩ := h (e.symm f') ((mem_place e he E f').1 hf')
    refine ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_ne_zero e).2 hb0, ?_, ?_⟩
    · rw [ord_place]
      exact hord
    · rw [← hfb, map_mul, e.apply_symm_apply]
