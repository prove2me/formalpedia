-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.exists_invariant_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:49.66789+00:00
-- url     : https://prove2.me/submissions/1e2c5416-a076-42c1-a4bd-64b875a36b0e

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_92.hex_1d.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_dual_apply_eq_one
import Theorems.hex_ce.hex_1c.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_add_left
import Theorems.hex_af.hex_4f.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_smul_left
import Theorems.hex_8b.hex_97.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_swap
import Theorems.hex_a4.hex_6a.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_apply
import Theorems.hex_fb.hex_0f.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_self
import Theorems.hex_6c.hex_7d.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_herm_self_pos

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
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπ : IsAdmissible π) [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) :
    ∃ B : V → V → ℂ, (∀ v₁ v₂ w, B (v₁ + v₂) w = B v₁ w + B v₂ w) ∧
      (∀ (c : ℂ) v w, B (c • v) w = c * B v w) ∧ (∀ v w, B w v = conj (B v w)) ∧
      (∀ h v w, B (π h v) (π h w) = B v w) ∧ ∀ v, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0 := by
  obtain ⟨u, ψ₀, h₀⟩ := exists_dual_apply_eq_one hπ.1
  have hψ₀ : (ψ₀ : Module.Dual ℂ V) ≠ 0 := fun h => by
    rw [h] at h₀
    simp at h₀
  refine ⟨herm Z ν π ψ₀, herm_add_left hπ2 hπ.1 ψ₀, herm_smul_left _, herm_swap _,
    herm_apply hπ2 _, fun v hv => ?_⟩
  rw [herm_self, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_herm_self_pos hπ2 hπ.1 ψ₀ hψ₀ hv, rfl⟩
end GroundTheory.Automorphic.SchurOrthogonality
