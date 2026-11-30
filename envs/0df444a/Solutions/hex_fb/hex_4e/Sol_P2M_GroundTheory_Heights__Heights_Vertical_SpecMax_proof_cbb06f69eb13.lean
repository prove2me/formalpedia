-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_proof_cbb06f69eb13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T05:28:49.627712+00:00
-- url     : https://prove2.me/submissions/544f8302-e2c9-4842-87e9-8f0a2e5b24b7

import Mathlib
import Definitions.hex_b0.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_IntToFracInjective
import Definitions.hex_65.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_StatementsSecIdealOfPrime
import Definitions.hex_91.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecMax
import Theorems.hex_af.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Vertical_secIdealOf_eq_map_a897c8efb2fb
import Theorems.hex_71.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_toSecB_C_52fd5bf567a3
import Theorems.hex_9a.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_mem_maximalIdeal_of_mem_489a7b394ad8
import Theorems.hex_c2.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_exists_secCoord_not_mem_87db2953a5a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Heights₂.Heights.Vertical
namespace SpecMax
theorem _root_.solution (h1 : SecBFinite.Statement) (h2 : SecIdealOfPrime.Statement) : SpecMax.Statement := by
  intro K _ _ n e I f v hI hf
  have := h1 K n e I f v hI hf
  have hcomp : ∀ W ∈ specComps I v, integralModel I ⊔ Ideal.map C v.asIdeal ≤ W := fun W hW => hW.1.1.2

  have hmax : ∀ W ∈ specComps I v, (secIdealOf e I v W).IsMaximal := by
    intro W hW
    obtain ⟨hprime, -⟩ := h2 K n e I f v hI hf W hW
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ParDVR e n v) _ ?_
    have hle : IsLocalRing.maximalIdeal (ParDVR e n v) ≤
        (secIdealOf e I v W).comap (algebraMap (ParDVR e n v) (SecB e I v)) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      change Ideal.map C v.asIdeal ≤ _
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap]
      rw [← toSecB_C, secIdealOf_eq_map]
      exact Ideal.mem_map_of_mem _ (hcomp W hW (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha)))
    rw [← (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_ne_top _ hprime.ne_top) hle]
    exact IsLocalRing.maximalIdeal.isMaximal _
  refine ⟨hmax, fun 𝔫 h𝔫 => ?_⟩

  set W' := 𝔫.comap (toSecB e I v) with hW'
  have hR : 𝔫.comap (algebraMap (ParDVR e n v) (SecB e I v)) = IsLocalRing.maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have hle : integralModel I ⊔ Ideal.map C v.asIdeal ≤ W' := by
    refine sup_le (fun p hp => ?_) ?_
    · have h0 : toSecB e I v p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp)))
      rw [hW', Ideal.mem_comap, h0]
      exact 𝔫.zero_mem
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, hW', Ideal.mem_comap, toSecB_C, ← Ideal.mem_comap, hR]
      exact mem_maximalIdeal_of_mem e v ha
  obtain ⟨W, hWmin, hWle⟩ := Ideal.exists_minimalPrimes_le (J := W') hle
  obtain ⟨j, hj⟩ := exists_secCoord_not_mem e I v 𝔫 h𝔫.ne_top
  have hW : W ∈ specComps I v := ⟨hWmin, ⟨j, fun h => hj (hWle h)⟩⟩
  have heq : secIdealOf e I v W = 𝔫 := by
    refine (hmax W hW).eq_of_le h𝔫.ne_top ?_
    rw [secIdealOf_eq_map, Ideal.map_le_iff_le_comap]
    exact hWle
  refine ⟨W, ⟨hW, heq⟩, fun W₁ ⟨hW₁, heq₁⟩ => ?_⟩
  rw [← (h2 K n e I f v hI hf W₁ hW₁).2, ← (h2 K n e I f v hI hf W hW).2, heq, heq₁]
end SpecMax
end GroundTheory.Heights₂.Heights.Vertical
