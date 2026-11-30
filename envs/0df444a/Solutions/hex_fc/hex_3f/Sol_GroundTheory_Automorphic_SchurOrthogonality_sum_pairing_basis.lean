-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.sum_pairing_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:57:10.400933+00:00
-- url     : https://prove2.me/submissions/69c76398-4354-43db-8b7e-d6e9a0266588

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Theorems.hex_95.hex_3d.Thm_GroundTheory_Automorphic_SchurOrthogonality_mem_smoothVectors_dual_of_finiteDimensional
import Theorems.hex_d3.hex_bc.Thm_GroundTheory_Automorphic_SchurOrthogonality_integrable_coeffProd
import Theorems.hex_1e.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_c0.hex_f6.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_inv_apply_apply
import Theorems.hex_ea.hex_6f.Thm_GroundTheory_Automorphic_SchurOrthogonality_sameCentralCharacter_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] [CompactSpace (G ⧸ Z)]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [FiniteDimensional ℂ V] (hπ2 : IsSquareIntegrable Z ν π)
    (hπs : IsSmooth π) (v : V) (ψ : smoothVectors (Representation.dual π)) :
    ∑ j, pairing Z ν π π v ((Module.finBasis ℂ V).coord j) ((Module.finBasis ℂ V) j) ψ =
      (ν.real univ : ℂ) * (ψ : Module.Dual ℂ V) v := by
  have := isInvInvariant_of_isMulRightInvariant Z ν
  set b := Module.finBasis ℂ V
  let c : Fin (Module.finrank ℂ V) → smoothVectors (Representation.dual π) := fun j =>
    ⟨b.coord j, mem_smoothVectors_dual_of_finiteDimensional hπs _⟩
  unfold pairing
  have hI : ∀ j ∈ Finset.univ, Integrable
      (fun q : G ⧸ Z => coeffProd π π v (b.coord j) (b j) ψ q.out) ν := fun j _ =>
    integrable_coeffProd hπ2 hπ2 (sameCentralCharacter_self hπ2) hπs hπs v (c j) (b j) ψ
  rw [← integral_finsetSum _ hI]
  have hpt : ∀ q : G ⧸ Z, ∑ j, coeffProd π π v (b.coord j) (b j) ψ q.out =
      (ψ : Module.Dual ℂ V) v := by
    intro q
    simp only [coeffProd]
    have : ∑ j, b.coord j (π q.out v) * (ψ : Module.Dual ℂ V) (π q.out⁻¹ (b j)) =
        (ψ : Module.Dual ℂ V) (π q.out⁻¹ (∑ j, b.coord j (π q.out v) • b j)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [this]
    simp only [Basis.coord_apply, Basis.sum_repr, rep_inv_apply_apply]
  simp only [hpt, integral_const, Complex.real_smul]
end GroundTheory.Automorphic.SchurOrthogonality
