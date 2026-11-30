-- Prove2me | solution 1 for GlobalTheory.BaseRing.away_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:10.783057+00:00
-- url     : https://prove2.me/submissions/10112bfb-528c-471d-a517-55631ebaa08a

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
namespace GlobalTheory.BaseRing
theorem _root_.solution {R R' : Subring ℂ} (h : R ≤ R') (s : R) (hs : (s : ℂ) ≠ 0)
    (hi : (s : ℂ)⁻¹ ∈ R') (G : Set ℂ)
    (hG : R' = Subring.closure G) (hx : ∀ g ∈ G, g ∈ R ∨ g = (s : ℂ)⁻¹) :
    letI := (Subring.inclusion h).toAlgebra
    IsLocalization.Away s R' := by
  letI := (Subring.inclusion h).toAlgebra
  have key : ∀ z ∈ Subring.closure G, ∃ n : ℕ, z * (s : ℂ) ^ n ∈ R := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem g hg =>
      rcases hx g hg with h1 | h1
      · exact ⟨0, by simpa using h1⟩
      · exact ⟨1, by rw [h1, pow_one, inv_mul_cancel₀ hs]; exact R.one_mem⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have := R.add_mem (R.mul_mem hn (R.pow_mem s.2 m)) (R.mul_mem hm (R.pow_mem s.2 n))
      convert this using 1
      ring
    | neg a _ ha =>
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, by rw [neg_mul]; exact R.neg_mem hn⟩
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      convert R.mul_mem hn hm using 1
      ring
  refine IsLocalization.Away.mk s ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ hs))
  · intro z
    obtain ⟨n, hn⟩ := key z (hG ▸ z.2)
    exact ⟨n, ⟨_, hn⟩, Subtype.ext (by simp [RingHom.algebraMap_toAlgebra])⟩
  · intro a b hab
    have : a = b := Subring.inclusion_injective h hab
    exact ⟨0, by rw [this]⟩
end GlobalTheory.BaseRing
