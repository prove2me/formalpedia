-- Prove2me | solution 1 for GroundTheory.ProfCoh.isDiscreteRep_iff_forall_exists_openNormalSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:16:19.61691+00:00
-- url     : https://prove2.me/submissions/b315a83c-fba7-41ca-8450-1387234a9db5

import Definitions.hex_5f.hex_a1.Def_GroundTheory_ProfiniteCohomology_DiscreteModules
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits Topology
universe w u v
variable {k : Type u} {G : Type v} [CommRing k] [Group G]
variable [TopologicalSpace G]
variable [IsTopologicalGroup G]
theorem _root_.solution [CompactSpace G] (A : Rep.{w} k G) :
    IsDiscreteRep A ↔
      ∀ a : A, ∃ U : OpenNormalSubgroup G, a ∈ Representation.invariants (A.ρ.comp U.toSubgroup.subtype)  := by
  constructor
  · intro h a
    have ho := h.isOpen_stabilizer a
    set S := GroundTheory.ProfCoh.stabilizer A.ρ a with hS
    haveI : Finite (G ⧸ S) := Subgroup.quotient_finite_of_isOpen S ho
    haveI : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hSc : IsClosed (S : Set G) := Subgroup.isClosed_of_isOpen S ho
    have hcore : IsClosed (S.normalCore : Set G) := by
      have : (S.normalCore : Set G) = ⋂ g : G, (fun x => g * x * g⁻¹) ⁻¹' (S : Set G) := by
        ext x; simp [Subgroup.normalCore]
      rw [this]
      exact isClosed_iInter fun g => hSc.preimage (by fun_prop)
    have hco : IsOpen (S.normalCore : Set G) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcore
    refine ⟨{ toSubgroup := S.normalCore, isOpen' := hco }, ?_⟩
    intro u
    exact S.normalCore_le u.2
  · intro h
    refine ⟨fun a => ?_⟩
    obtain ⟨U, hU⟩ := h a
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) ?_ U.isOpen'
    intro u hu
    exact hU ⟨u, hu⟩
