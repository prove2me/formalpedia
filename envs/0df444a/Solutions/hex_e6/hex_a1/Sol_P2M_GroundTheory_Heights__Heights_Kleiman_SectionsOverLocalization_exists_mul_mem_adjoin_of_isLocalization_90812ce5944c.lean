-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:19.066859+00:00
-- url     : https://prove2.me/submissions/0c86871f-23a2-4a0b-9dff-4da118931b37

import Mathlib
import Definitions.hex_32.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsMore
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {S : Type*} [CommRing S] {S' : Type*} [CommRing S'] [Algebra S S']
    {Ω : Type*} [Field Ω] [Algebra S Ω] [Algebra S' Ω] [IsScalarTower S S' Ω] (M : Submonoid S)
    [IsLocalization M S'] (s : Set Ω) {w : Ω} (hw : w ∈ Algebra.adjoin S' s) :
    ∃ m ∈ M, algebraMap S Ω m * w ∈ Algebra.adjoin S s := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, M.one_mem, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M r
    refine ⟨m, m.2, ?_⟩
    have e : algebraMap S Ω m * algebraMap S' Ω (IsLocalization.mk' S' a m) = algebraMap S Ω a := by
      rw [IsScalarTower.algebraMap_apply S S' Ω, IsScalarTower.algebraMap_apply S S' Ω a, ← map_mul,
        IsLocalization.mk'_spec']
    rw [e]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨m₁, hm₁, h₁⟩ := hx
    obtain ⟨m₂, hm₂, h₂⟩ := hy
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, ?_⟩
    have e : algebraMap S Ω (m₁ * m₂) * (x + y) =
        algebraMap S Ω m₂ * (algebraMap S Ω m₁ * x) + algebraMap S Ω m₁ * (algebraMap S Ω m₂ * y) := by
      rw [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) h₁) (mul_mem (Subalgebra.algebraMap_mem _ _) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨m₁, hm₁, h₁⟩ := hx
    obtain ⟨m₂, hm₂, h₂⟩ := hy
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, ?_⟩
    have e : algebraMap S Ω (m₁ * m₂) * (x * y) = (algebraMap S Ω m₁ * x) * (algebraMap S Ω m₂ * y) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem h₁ h₂
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
