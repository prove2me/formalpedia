-- Prove2me | solution 1 for Scott1972.ContinuousLattice.proposition_3_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:43:32.868248+00:00
-- url     : https://prove2.me/submissions/178a9141-97fd-4d36-8f29-25e496d24cb8

import Definitions.hex_b6.hex_87.Def_Scott1972_ContinuousLattice_MilnerCorrection
import Definitions.hex_9f.hex_e3.Def_Scott1972_ContinuousLattice_ScottMaps
import Definitions.hex_38.hex_67.Def_Scott1972_ContinuousLattice_Injective
import Mathlib.Order.Preorder.Finite
import Definitions.hex_06.hex_9b.Def_Scott1972_ContinuousLattice_Constructions
import Theorems.hex_e3.hex_a1.Thm_Scott1972_ContinuousLattice_scottExtend_eq_of_continuous
import Theorems.hex_d5.hex_f2.Thm_Scott1972_ContinuousLattice_scottExtend_continuous
import Theorems.hex_12.hex_96.Thm_Scott1972_ContinuousLattice_scottExtend_maximal

set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Topology Set
variable {D : Type*} [CompleteLattice D]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : Type*} [CompleteLattice E]
namespace Scott1972.ContinuousLattice
theorem _root_.solution (hE : IsContinuousLattice E) (e : X → Y) (he : IsEmbedding e)
    (f : X → E) (hf : @Continuous X E _ scottTopologicalSpace f) :
    @Continuous Y E _ scottTopologicalSpace (scottExtend e f)
      ∧ (∀ x, scottExtend e f (e x) = f x)
      ∧ (∀ f' : Y → E, @Continuous Y E _ scottTopologicalSpace f' → (∀ x, f' (e x) = f x) →
          ∀ y, f' y ≤ scottExtend e f y) :=
  ⟨scottExtend_continuous hE e f,
   fun x => scottExtend_eq_of_continuous hE e he f hf x,
   fun f' hf' h_ext y => scottExtend_maximal hE e hf' h_ext y⟩
end Scott1972.ContinuousLattice
