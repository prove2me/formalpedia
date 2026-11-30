-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.BStep.relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:06:20.5746+00:00
-- url     : https://prove2.me/submissions/cec3a0f5-8d97-4f0c-b95e-27fd5e57a85a

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_f0.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsClosedGzS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BStep
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
open scoped Pointwise
namespace PositivityTheory.RgUd.T.Nil.Orb.BStep
theorem _root_.solution {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {J A : Subgroup H}
    (hJ : IsCompact (J : Set H)) (hA : IsOpen (A : Set H)) : A.relIndex J ≠ 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hA' : IsOpen ((A.subgroupOf J : Subgroup J) : Set J) := by
    rw [Subgroup.coe_subgroupOf]
    exact hA.preimage continuous_subtype_val
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun g : J => g • ((A.subgroupOf J : Subgroup J) : Set J))
    (fun g => by
      rw [← Set.image_smul]
      exact (Homeomorph.mulLeft g).isOpenMap _ hA')
    (fun x _ => Set.mem_iUnion.2 ⟨x, ⟨1, (A.subgroupOf J).one_mem, mul_one x⟩⟩)
  have hc : ⋃ i ∈ t, (fun g : J => g) i • ((A.subgroupOf J : Subgroup J) : Set J) = Set.univ :=
    Set.eq_univ_of_univ_subset ht
  have := Subgroup.finiteIndex_of_leftCoset_cover_const hc
  exact Subgroup.finiteIndex_iff.mp this
end PositivityTheory.RgUd.T.Nil.Orb.BStep
