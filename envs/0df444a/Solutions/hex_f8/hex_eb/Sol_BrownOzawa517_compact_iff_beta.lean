-- Prove2me | solution 1 for BrownOzawa517.compact_iff_beta
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:55:10.347649+00:00
-- url     : https://prove2.me/submissions/4bd55ccd-9dc4-4baf-baf4-0207ad0acf24

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517
import Theorems.hex_79.hex_c7.Thm_BrownOzawa517_amenable_beta_of_compact

universe u v

section
noncomputable section
namespace BrownOzawa517
variable {G : Type u} [Group G]

variable [TopologicalSpace G] [DiscreteTopology G]

scoped instance betaContinuous : ContinuousConstSMul G (StoneCech G) :=
  ⟨continuous_left⟩

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

end BrownOzawa517
end

end

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
theorem solution :
    HasCompactAmenableAction G ↔ AmenableAction G (StoneCech G) := by
  constructor
  · rintro ⟨Y, t, c, h, ⟨y⟩, a, b, ha⟩
    exact amenable_beta_of_compact y ha
  · intro h
    exact ⟨StoneCech G, inferInstance, inferInstance, inferInstance,
      ⟨stoneCechUnit 1⟩, betaAction, betaContinuous, h⟩
