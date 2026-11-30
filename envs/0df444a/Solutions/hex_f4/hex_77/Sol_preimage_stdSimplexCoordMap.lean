-- Prove2me | solution 1 for preimage_stdSimplexCoordMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:10:11.26643+00:00
-- url     : https://prove2.me/submissions/e48315d4-dc99-462f-a9e8-90d5b3ab7601

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate


attribute [local simp] preimage_stdSimplex_perm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]
theorem _root_.solution (i : ι) :
    stdSimplexCoordMap i ⁻¹' Convexity.StdSimplex.coordinateSet R ι = stdSimplexFreeCoords i := by
  ext x
  simp only [Set.mem_preimage, Convexity.StdSimplex.coordinateSet, stdSimplexFreeCoords, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, ?_⟩
    · intro j
      have hj := hpos j.1
      rw [stdSimplexCoordMap_apply_of_ne i j.1 j.2 x] at hj
      exact hj
    · have hi := hpos i
      rw [stdSimplexCoordMap_apply_self] at hi
      exact sub_nonneg.mp hi
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        rw [stdSimplexCoordMap_apply_self]
        exact sub_nonneg.mpr hsum
      · simpa [stdSimplexCoordMap_apply_of_ne, hji] using hpos ⟨j, hji⟩
    · exact sum_stdSimplexCoordMap i x
