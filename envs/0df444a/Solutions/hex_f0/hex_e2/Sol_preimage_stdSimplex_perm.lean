-- Prove2me | solution 1 for preimage_stdSimplex_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:55:48.246064+00:00
-- url     : https://prove2.me/submissions/98b49218-afd3-4580-8024-a6bb7c2a2883

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
variable [Semiring R] [PartialOrder R]
theorem _root_.solution (σ : Equiv.Perm ι) :
    (fun u : ι → R => u ∘ σ) ⁻¹' Convexity.StdSimplex.coordinateSet R ι = Convexity.StdSimplex.coordinateSet R ι := by
  ext u
  simp only [Set.mem_preimage, Convexity.StdSimplex.coordinateSet, Set.mem_ofPred_eq, Function.comp_apply,
    Equiv.sum_comp σ u]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => by simpa using h1 (σ.symm i), h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun i => h1 (σ i), h2⟩⟩
