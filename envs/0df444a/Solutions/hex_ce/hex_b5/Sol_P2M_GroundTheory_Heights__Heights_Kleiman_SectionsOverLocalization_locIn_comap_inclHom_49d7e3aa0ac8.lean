-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_inclHom_49d7e3aa0ac8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:07:39.560141+00:00
-- url     : https://prove2.me/submissions/fdc170fd-853d-411f-aa1e-612a679e0422

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
import Theorems.hex_26.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_algebraMap_not_mem_prime_9ad8cad6ef0f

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (A' : Subalgebra S' Ω) (hle : ∀ a ∈ A, a ∈ A')
    (hden : ∀ a ∈ A', ∃ m ∈ M, algebraMap S Ω m * a ∈ A) (p' : Ideal A') (hp' : p'.IsPrime) :
    locIn A' p' = locIn A (p'.comap (inclHom A A' hle)) := by
  apply le_antisymm
  · refine Subring.closure_le.mpr ?_
    rintro u ⟨a', b', hb', rfl⟩
    obtain ⟨m₁, hm₁, h₁⟩ := hden a' a'.2
    obtain ⟨m₂, hm₂, h₂⟩ := hden b' b'.2
    have n₁ := (algebraMap_mem_units M hm₁ A').1
    have n₂ := (algebraMap_mem_units M hm₂ A').1
    have nb : (b' : Ω) ≠ 0 := fun h => hb' (by rw [show b' = 0 from Subtype.ext h]; exact p'.zero_mem)
    refine Subring.subset_closure ⟨⟨_, mul_mem (Subalgebra.algebraMap_mem A m₂) h₁⟩,
      ⟨_, mul_mem (Subalgebra.algebraMap_mem A m₁) h₂⟩, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      intro h
      have e : inclHom A A' hle ⟨_, mul_mem (Subalgebra.algebraMap_mem A m₁) h₂⟩ =
          ⟨algebraMap S Ω m₁, (algebraMap_mem_units M hm₁ A').2.1⟩ *
            (⟨algebraMap S Ω m₂, (algebraMap_mem_units M hm₂ A').2.1⟩ * b') := Subtype.ext rfl
      rw [e] at h
      rcases hp'.mem_or_mem h with h | h
      · exact algebraMap_not_mem_prime M hm₁ A' p' hp' h
      rcases hp'.mem_or_mem h with h | h
      · exact algebraMap_not_mem_prime M hm₂ A' p' hp' h
      · exact hb' h
    · show (a' : Ω) / b' = algebraMap S Ω m₂ * (algebraMap S Ω m₁ * a') /
        (algebraMap S Ω m₁ * (algebraMap S Ω m₂ * b'))
      field_simp
  · refine Subring.closure_le.mpr ?_
    rintro u ⟨a, b, hb, rfl⟩
    exact Subring.subset_closure ⟨inclHom A A' hle a, inclHom A A' hle b, hb, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
