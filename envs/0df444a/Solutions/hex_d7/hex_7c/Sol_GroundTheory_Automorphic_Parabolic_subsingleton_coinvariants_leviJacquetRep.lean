-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.subsingleton_coinvariants_leviJacquetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:19.555093+00:00
-- url     : https://prove2.me/submissions/5cbf3e60-2193-4993-8d89-2a2c7a442ceb

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Theorems.hex_51.hex_12.Thm_GroundTheory_Automorphic_Parabolic_mk_mk_apply_of_mem_leviUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ δ : Fin n → ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ (levi F n β) U}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) (hγδ : Refines γ δ)
    (hs : Subsingleton (LeviJacquetModule β δ ρ)) :
    Subsingleton (Representation.Coinvariants
      ((leviJacquetRep h ρ).comp (leviUnipotent F n γ δ).subtype)) := by
  set q' := Representation.Coinvariants.mk
    ((leviJacquetRep h ρ).comp (leviUnipotent F n γ δ).subtype)
  set q := Representation.Coinvariants.mk (ρ.comp (leviUnipotent F n β γ).subtype)
  have hker : Representation.Coinvariants.ker (ρ.comp (leviUnipotent F n β δ).subtype) ≤
      LinearMap.ker (q' ∘ₗ q) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨u, w⟩, rfl⟩
    show q' (q (ρ (u : levi F n β) w - w)) = 0
    rw [map_sub q, map_sub q', sub_eq_zero]
    exact mk_mk_apply_of_mem_leviUnipotent h hγδ u w
  have hzero : ∀ x : U, q' (q x) = 0 := by
    intro x
    have hx : x ∈ Representation.Coinvariants.ker (ρ.comp (leviUnipotent F n β δ).subtype) :=
      (Representation.Coinvariants.mk_eq_zero _).1 (Subsingleton.elim _ _)
    exact hker hx
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Representation.Coinvariants.mk_surjective _ a
  obtain ⟨a, rfl⟩ := Representation.Coinvariants.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective _ b
  obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective _ b
  exact (hzero a).trans (hzero b).symm
end GroundTheory.Automorphic.Parabolic
