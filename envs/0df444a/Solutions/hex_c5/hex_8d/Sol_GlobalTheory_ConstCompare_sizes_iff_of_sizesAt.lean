-- Prove2me | solution 1 for GlobalTheory.ConstCompare.sizes_iff_of_sizesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:57:53.413313+00:00
-- url     : https://prove2.me/submissions/a62f46b5-3e5a-49ef-963e-a8beb5ce279d

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_56.hex_e8.Thm_GlobalTheory_ConstCompare_sizes_iff
import Theorems.hex_a3.hex_1a.Thm_GlobalTheory_ConstCompare_fr_le
import Theorems.hex_a2.hex_a6.Thm_GlobalTheory_ConstCompare_sizes_bounds_of_sizesAt
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (L : SizeData₂ D) (h : SizesAt L) {C : ℝ} (hC : 2 * L.Ct ≤ C) :
    (WeightAlgebra.ParA L C ∧ (2 * (D.R.f : ℝ) * (D.R.m : ℝ)) ^ 4 ≤ D.host.rdE ^ 3) ↔ DimensionConstantBounds.Sizes L C := by
  obtain ⟨r1, r2, r3⟩ := sizes_bounds_of_sizesAt L h
  constructor
  · rintro ⟨a, b⟩
    exact ((sizes_iff L C).1 ⟨a, r1, r2, b⟩).1
  · intro a
    exact ⟨((sizes_iff L C).2 ⟨a, fr_le L hC, r3⟩).1, a.2.2.2.2.2.2⟩
end GlobalTheory.ConstCompare
