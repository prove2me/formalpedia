-- Prove2me | solution 1 for Besicovitch.SixPointPacking.virtualDiameter_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:51:35.141427+00:00
-- url     : https://prove2.me/submissions/a1bb545d-73b8-4b7e-ae66-9b448edb8962

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
namespace Besicovitch.SixPointPacking
theorem _root_.solution : 0 ≤ packing.virtualDiameter := by
  obtain ⟨index, hindex⟩ := packing.support_nonempty
  let i : packing.support := ⟨index, hindex⟩
  exact (add_nonneg (add_nonneg dist_nonneg (packing.radius i).property.1)
    (packing.radius i).property.1).trans (packing.pair_le_virtualDiameter i i)
end Besicovitch.SixPointPacking
