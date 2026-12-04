-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.isAdmissible_restrictedTensorRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:35.169835+00:00
-- url     : https://prove2.me/submissions/cc8359e1-70b8-456f-add9-a3ab6aa8a1b3

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_77.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Restricted
import Definitions.hex_29.hex_7d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TotallyDisconnectedSpaceRestrictedProduct
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Theorems.hex_f5.hex_3e.Thm_GroundTheory_Automorphic_RestrictedTensor_finiteDimensional_range_windowEmbed
import Theorems.hex_7b.hex_6d.Thm_GroundTheory_Automorphic_RestrictedTensor_le_range_windowEmbed
import Theorems.hex_5f.hex_34.Thm_GroundTheory_Automorphic_RestrictedTensor_exists_boxSubgroup_subset
import Theorems.hex_df.hex_36.Thm_GroundTheory_Automorphic_fixedVectors_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution (hπ : ∀ v, IsAdmissible (π v))
    (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
    (hgel : ∀ᶠ v in cofinite, ∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v) :
    IsAdmissible (restrictedTensorRep π ξ hξ) := by
  classical
  have hπs : ∀ v, IsSmooth (π v) := fun v => (hπ v).1
  refine ⟨isSmooth_restrictedTensorRep hπs hξ, fun H hHc hHo => ?_⟩
  obtain ⟨K', hK'c, hK'o, -, hK'e, hsub⟩ := exists_boxSubgroup_subset
    (fun v => isCompact_iff_compactSpace.2 (hKc v)) (hHo.mem_nhds H.one_mem)
  set S : Finset ι := ((Filter.eventually_cofinite.1 ((hK'e.and hgel).and hξ))).toFinset
  have hS : ∀ v ∉ S, K' v = K v ∧ (∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v) ∧
      ξ v ∈ fixedVectors (π v) (K v) := fun v hv => by simpa [S] using hv
  have hle := le_range_windowEmbed hπ hξ hK'c hK'o hK'e S (fun v hv => (hS v hv).1)
    (fun v hv => (hS v hv).2.1) (fun v hv => (hS v hv).2.2)
  have hfin := finiteDimensional_range_windowEmbed hπ hK'c hK'o (ξ := ξ) S
  have hbox : FiniteDimensional ℂ (fixedVectors (restrictedTensorRep π ξ hξ) (boxSubgroup K K')) := by
    let f := ((restrictedTensor ξ).subtype ∘ₗ
      (fixedVectors (restrictedTensorRep π ξ hξ) (boxSubgroup K K')).subtype)
    have hf : ∀ a b, f a = f b → a = b := fun a b h => Subtype.ext (Subtype.ext h)
    let f' := LinearMap.codRestrict (LinearMap.range (windowEmbed (π := π) (K' := K') ξ S)) f
      (fun t => hle ⟨t, t.2, rfl⟩)
    exact Module.Finite.of_injective f' (fun a b h => hf a b (by
      have := congrArg Subtype.val h
      simpa [f'] using this))
  exact Submodule.finiteDimensional_of_le (fixedVectors_antitone _ hsub)
end GroundTheory.Automorphic.RestrictedTensor
