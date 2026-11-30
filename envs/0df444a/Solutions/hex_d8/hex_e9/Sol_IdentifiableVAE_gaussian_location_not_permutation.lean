-- Prove2me | solution 1 for IdentifiableVAE.gaussian_location_not_permutation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:02:02.455128+00:00
-- url     : https://prove2.me/submissions/ead3ddfb-0ec8-49e1-a82b-604d36774ff9

import Mathlib
import Definitions.hex_72.hex_9b.Def_IdentifiableVAE_Basic

open MeasureTheory

namespace IdentifiableVAE

theorem _root_.solution {n d m : ℕ} (hn : 2 ≤ n) (hnd : n ≤ d)
    (U : Set (Fin m → ℝ))
    (Pε : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Pε] (hPε : Pε ≪ volume)
    (θ : Param n d m 1) (hθ : IsParam θ U)
    (hT : ∀ i t, θ.T i 0 t = t) (hQ : ∀ i t, θ.Q i t = Real.exp (-t ^ 2)) :
    ∃ θ' : Param n d m 1, IsParam θ' U ∧ (∀ u ∈ U, obsLaw Pε θ u = obsLaw Pε θ' u) ∧
      ¬ SimPAE θ θ' := by
  classical
  have factor (ξ : Param n d m 1) (ht : ∀ i t, ξ.T i 0 t = t)
      (hq : ∀ i t, ξ.Q i t = Real.exp (-t^2)) (u) (i) (t) :
      unnormFactor ξ u i t = Real.exp ((ξ.lam u i 0 / 2)^2) *
        Real.exp (-(t - ξ.lam u i 0 / 2)^2) := by
    simp only [unnormFactor, expoTerm, hq, Fin.sum_univ_one, ht, ← Real.exp_add]
    congr 1
    ring
  have normalizer (ξ : Param n d m 1) (ht : ∀ i t, ξ.T i 0 t = t)
      (hq : ∀ i t, ξ.Q i t = Real.exp (-t^2)) (u) (i) : normConst ξ u i =
      Real.exp ((ξ.lam u i 0 / 2)^2) * Real.sqrt Real.pi := by
    unfold normConst
    simp_rw [factor ξ ht hq]
    rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => Real.exp (-t^2))]
    congr 1
    simpa using integral_gaussian (1 : ℝ)
  have density (ξ : Param n d m 1) (ht : ∀ i t, ξ.T i 0 t = t)
      (hq : ∀ i t, ξ.Q i t = Real.exp (-t^2)) (u) (z) : priorDensity ξ u z =
      Real.exp (-(∑ i, (z i - ξ.lam u i 0 / 2)^2)) / (Real.sqrt Real.pi)^n := by
    unfold priorDensity
    simp_rw [factor ξ ht hq, normalizer ξ ht hq, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    simp
  have noBlock (η : Param n d m 1) (R : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
      (hf : ∀ w, η.f w = θ.f (R w))
      (hTη : ∀ i t, η.T i 0 t = t) (hzero : R 0 = 0)
      (hmix : ∃ i a b : Fin n, a ≠ b ∧ R (Pi.single a 1) i ≠ 0 ∧ R (Pi.single b 1) i ≠ 0) :
      ¬ SimPAE θ η := by
    rintro ⟨A, c, hunit, ⟨σ, hs⟩, hrel⟩
    obtain ⟨i, a, b, hab, ha, hb⟩ := hmix
    -- A continuous inverse allows the a.e. affine identity to extend to every point.
    have row (w : Fin n → ℝ) : (A.mulVec (suffStat η w) + c) (i,0) =
        A (i,0) (σ i,0) * w (σ i) + c (i,0) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_one, suffStat, hTη]
      rw [Finset.sum_eq_single (σ i)]
      · intro j _ hj
        rw [hs i 0 j 0 hj, zero_mul]
      · simp
    have he : (fun z : Fin n → ℝ => z i) =ᵐ[volume]
        fun z => A (i,0) (σ i,0) * R.symm z (σ i) + c (i,0) := by
      filter_upwards [hrel] with z hz
      obtain ⟨w, hw, hh⟩ := hz
      have hw' := hθ.injective_f ((hf w).symm.trans hw)
      subst z
      simpa [suffStat, hT] using (congrFun hh (i,0)).trans (row w)
    have hall := Measure.eq_of_ae_eq he (continuous_apply i)
      ((continuous_const.mul ((continuous_apply _).comp R.symm.continuous)).add continuous_const)
    have atw (w : Fin n → ℝ) := congrFun hall (R w)
    simp only [Homeomorph.symm_apply_apply] at atw
    have hc : c (i,0) = 0 := by simpa [hzero] using (atw 0).symm
    by_cases h : σ i = a
    · apply hb
      simpa [hc, Pi.single_eq_of_ne (h.trans_ne hab)] using atw (Pi.single b 1)
    · apply ha
      simpa [hc, Pi.single_eq_of_ne h] using atw (Pi.single a 1)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single a 1 + EuclideanSpace.single b 2
  let S := Submodule.reflection (ℝ ∙ v)
  let q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let R := q.symm.trans (S.toContinuousLinearEquiv.trans q)
  have hnorm : ‖v‖^2 = 5 := by
    norm_num [v, norm_add_sq_real, EuclideanSpace.inner_single_right, PiLp.single_apply, hab, hab.symm]
  have mix : ∃ i j l : Fin n, j ≠ l ∧ R (Pi.single j 1) i ≠ 0 ∧ R (Pi.single l 1) i ≠ 0 := by
    refine ⟨a,a,b,hab, ?_, ?_⟩
    all_goals
      change (S (EuclideanSpace.single _ 1)) a ≠ 0
      rw [show S = Submodule.reflection (ℝ ∙ v) from rfl, Submodule.reflection_singleton_apply]
      norm_num [hnorm, EuclideanSpace.inner_single_right, v, PiLp.single_apply, hab, hab.symm]
  have hpres : MeasurePreserving R volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp (S.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n)))
  let naturalParam := fun u i => θ.lam u i 0
  let η : Param n d m 1 := { θ with f := θ.f ∘ R, lam := fun u i _ => R.symm (naturalParam u) i }
  have hp : IsParam η U := by
    refine ⟨hθ.measurable_f.comp R.continuous.measurable, hθ.injective_f.comp R.injective,
      hθ.measurable_Q, hθ.pos_Q, hθ.measurable_T, ?_⟩
    intro u hu i
    change Integrable (fun t => unnormFactor η u i t)
    simp_rw [factor η hT hQ]
    have hg : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
    exact (hg.comp_sub_right _).const_mul _
  refine ⟨η, hp, ?_, noBlock η R.toHomeomorph (fun _ => rfl) hT (map_zero R) mix⟩
  intro u hu
  have sqnorm (z : Fin n → ℝ) : ∑ i, (R z i)^2 = ∑ i, (z i)^2 := by
    change (∑ i, (S (q.symm z) i)^2) = ∑ i, (q.symm z i)^2
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, S.norm_map]
  have transported (z) : priorDensity η u z = priorDensity θ u (R z) := by
    rw [density η hT hQ, density θ hT hQ]
    have hs := sqnorm (z - (1/2 : ℝ) • R.symm (naturalParam u))
    simp only [map_sub, map_smul, R.apply_symm_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, one_div] at hs
    congr 3
    simpa [η, naturalParam, div_eq_inv_mul] using hs.symm
  have hmap : (priorMeasure η u).map R = priorMeasure θ u := by
    ext s hs
    rw [Measure.map_apply R.continuous.measurable hs]
    unfold priorMeasure
    rw [withDensity_apply _ (R.continuous.measurable hs), withDensity_apply _ hs]
    simp_rw [transported]
    exact hpres.setLIntegral_comp_preimage_emb (R.continuous.measurable.measurableEmbedding R.injective)
      (fun z => ENNReal.ofReal (priorDensity θ u z)) s
  unfold obsLaw
  change Measure.conv _ Pε = Measure.conv ((priorMeasure η u).map (θ.f ∘ R)) Pε
  rw [← Measure.map_map hθ.measurable_f R.continuous.measurable, hmap]

end IdentifiableVAE
