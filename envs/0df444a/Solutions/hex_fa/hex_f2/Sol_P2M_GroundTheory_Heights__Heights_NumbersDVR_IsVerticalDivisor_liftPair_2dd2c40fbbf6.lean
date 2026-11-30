-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_liftPair_2dd2c40fbbf6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:51:44.472619+00:00
-- url     : https://prove2.me/submissions/1bde1d37-25d4-4b58-980a-bc40d26dae15

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_a7.hex_06.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftPairForm_51410cc3984d
import Theorems.hex_b1.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftPairForm_mem_iff_bab28ee4451e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_of_unit_off_special_da747d91115e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} {ι : K → Type} {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {M M' : ℕ} {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace IsVerticalDivisor
theorem _root_.solution [DecidableEq K] {y : (Σ k, ι k) → Ω} {pt : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ}
    (hpt : ∀ p : Σ k, ι k, pt ⟨some (some p.1), p.2⟩ = algebraMap Ω Φ (y p)) {ϖ : O} {b : K → ℤ}
    {f g : MRing ι O} (hD : IsVerticalDivisor (pointIdeal O y) ϖ b f g) :
    IsVerticalDivisor (pointIdeal O pt) ϖ (liftPairDeg b) (liftPairForm M M' f) (liftPairForm M M' g) := by
  obtain ⟨bf, bg, hbf, hbg, hb⟩ := hD.degrees
  refine IsVerticalDivisor.of_unit_off_special ⟨vdeg bf, vdeg bg, isMultiHomog_liftPairForm hbf,
    isMultiHomog_liftPairForm hbg, ?_⟩ (fun h => hD.num_not_mem ((liftPairForm_mem_iff hpt f).1 h))
    (fun h => hD.den_not_mem ((liftPairForm_mem_iff hpt g).1 h)) ?_
  · rw [← hb]
    funext o
    rcases o with _ | _ | k <;> simp [vdeg, liftPairDeg]
  · intro W hW hPW hrel hϖ
    let σ : MRing ι O →+* MRing (bundleIdx (bundleIdx ι M) M') O := (rename fun p : Σ k, ι k =>
      (⟨some (some p.1), p.2⟩ : Σ o, bundleIdx (bundleIdx ι M) M' o)).toRingHom
    have hσ : ∀ a, σ a = liftPairForm M M' a := fun _ => rfl
    have hW' : (W.comap σ).IsPrime := Ideal.comap_isPrime σ W
    have hPW' : pointIdeal O y ≤ W.comap σ := by
      intro a ha
      rw [Ideal.mem_comap, hσ]
      exact hPW ((liftPairForm_mem_iff hpt a).2 ha)
    have hrel' : IsRelevant (W.comap σ) := by
      intro k
      obtain ⟨i, hi⟩ := hrel (some (some k))
      refine ⟨i, ?_⟩
      rw [Ideal.mem_comap, hσ]
      simpa [liftPairForm] using hi
    have hϖ' : (C ϖ : MRing ι O) ∉ W.comap σ := by
      rw [Ideal.mem_comap, hσ]
      simpa [liftPairForm] using hϖ
    obtain ⟨u, v, hu, hv, h⟩ := hD.unit_off_special _ hW' hPW' hrel' hϖ'
    refine ⟨liftPairForm M M' u, liftPairForm M M' v, by rwa [← hσ, ← Ideal.mem_comap],
      by rwa [← hσ, ← Ideal.mem_comap], ?_⟩
    have e : liftPairForm M M' u * liftPairForm M M' f - liftPairForm M M' v * liftPairForm M M' g =
        liftPairForm M M' (u * f - v * g) := by
      simp only [liftPairForm, map_sub, map_mul]
    rw [e]
    exact (liftPairForm_mem_iff hpt _).2 h
end IsVerticalDivisor
end GroundTheory.Heights₂.Heights.NumbersDVR
