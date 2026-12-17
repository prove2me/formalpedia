-- Prove2me | solution 1 for SwitchbackFLD.conditional_average_cutoff_profile
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:01.982489+00:00
-- url     : https://prove2.me/submissions/f7479fa6-c5f7-4eb7-90bb-4452db28aad1

import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
import Theorems.hex_fa.hex_8f.Thm_SwitchbackFLD_conditional_demand_at_measurable_cutoff
open SwitchbackFLD MeasureTheory Filter Topology Set

private theorem mean_bound (f : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H) (h : ∀ t, 1≤t → |f t| ≤ H) (T : ℕ) :
    |cesaro f T| ≤ H := by
  rcases eq_or_ne T 0 with rfl|hT
  · simpa [cesaro] using hH
  have ht : 0 < (T:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
  unfold cesaro
  rw [abs_mul,abs_of_pos (by positivity : 0<1/(T:ℝ))]
  calc
    _ ≤ 1/(T:ℝ) * ∑ _t ∈ Finset.Icc 1 T, H := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun t ht => h t (Finset.mem_Icc.mp ht).1)
    _ = H := by simp;field_simp

private theorem mean_diff (f g : ℕ → ℝ) (T : ℕ) :
    cesaro f T - cesaro g T = cesaro (fun t => f t-g t) T := by simp [cesaro,Finset.sum_sub_distrib,mul_sub]

theorem solution (V Γ d0 ρ r H p : ℝ) (P : Population) (hP : IsModel V P) (hΓ : Assumption1 Γ P)
    (h4 : Assumption4 p Γ H d0 ρ r P) :
    ∃ (ν : Measure ℝ) (F : ℝ → ℝ → ℝ), IsProbabilityMeasure ν ∧
      (∀ᵐ g ∂ν, g ∈ Icc 0 Γ ∧ Differentiable ℝ (F g) ∧ Differentiable ℝ (deriv (F g)) ∧
        (∀ x, |F g x| ≤ H) ∧ ∀ x ∈ Ioo (p-r) (p+r), |deriv (deriv (F g)) x| ≤ H*ρ) ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ g ∈ Icc 0 Γ, 0 ≤ z g ∧ z g ∈ Ioo (p-r) (p+r)) →
        AEStronglyMeasurable (fun g => F g (z g)) ν ∧
        Tendsto (cesaro fun t => cutoffDemand P t z) atTop (𝓝 (∫ g, F g (z g) ∂ν)) := by
  obtain ⟨hH,hd0,hρ,hr,ν,dens,D,E,hprob,hsupp,hE,hfull,hdens,hD,hreg,hlim⟩ := h4
  letI := hprob
  let W t g x := D t g x * dens t g
  let F g x := limUnder atTop (cesaro fun t => W t g x)
  have aeE : ∀ᵐ g ∂ν, g ∈ E := ae_iff.mpr hfull
  have bounded (g) (hg : g ∈ E) (x) (t) (ht : 1≤t) : |W t g x| ≤ H := by
    have d := (hD t ht x).2.1 g
    have b := hreg g hg t ht
    dsimp [W]
    rw [abs_of_nonneg (mul_nonneg d.1 b.1)]
    exact (mul_le_of_le_one_left b.1 d.2).trans b.2.1
  have limit (g) (hg : g ∈ E) (x) : Tendsto (cesaro fun t => W t g x) atTop (𝓝 (F g x)) := by
    obtain ⟨L,hL⟩ := (hlim g hg).1 x
    rw [show F g x = L from hL.limUnder_eq];exact hL
  refine ⟨ν,F,hprob,aeE.mono (fun g hg => ⟨hE hg,(hlim g hg).2.1,(hlim g hg).2.2.1,
    fun x => le_of_tendsto (limit g hg x).abs (.of_forall (mean_bound _ _ hH.le (bounded g hg x))),?_⟩),?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' (mul_nonneg hH.le hρ.le)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hl (a) (ha : a ∈ Ioo (p-r) (p+r)) := (hlim g hg).2.2.2 a ha
    apply le_of_tendsto ((hl y hy).sub (hl x hx)).norm
    exact .of_forall fun T => by
      rw [Real.norm_eq_abs,mean_diff]
      apply mean_bound _ _ (by positivity)
      intro t ht
      have b := hreg g hg t ht
      have m := (convex_Ioo (p-r) (p+r)).norm_image_sub_le_of_norm_deriv_le
        (fun a ha => b.2.2.2.1.differentiableAt (isOpen_Ioo.mem_nhds ha))
        (fun a ha => b.2.2.2.2.2 a ha) hx hy
      rw [← sub_mul,abs_mul,abs_of_nonneg b.1]
      calc
        _ ≤ (ρ*|y-x|)*H := mul_le_mul m b.2.1 b.1 (by positivity)
        _ = _ := by rw [Real.norm_eq_abs];ring
  · intro z hz hzI
    let z' g := max (z g) 0
    have hz' : Measurable z' := hz.max measurable_const
    have ze (g) (hg : g ∈ Icc 0 Γ) : z' g = z g := max_eq_left (hzI g hg).1
    have elem (t : ℕ) (ht : 1 ≤ t) :
        AEStronglyMeasurable (fun g => W t g (z g)) ν ∧
        cutoffDemand P t z = ∫ g, W t g (z g) ∂ν := by
      let A := {ω | P.arr ω = t}
      have hA : MeasurableSet A := measurableSet_eq_fun hP.1 measurable_const
      let μ := P.μ.restrict A
      haveI : IsFiniteMeasure μ := ⟨by simp [μ,hP.2.2.2.2.2.1 t ht,A]⟩
      have eq (s : Set P.Ω) (hs : MeasurableSet s) : μ.real s = P.μ.real (A ∩ s) := by
        rw [measureReal_def,Measure.restrict_apply hs,inter_comm];rfl
      have rect x B (hB : MeasurableSet B) :
          μ.real {ω | P.pat ω ∈ B ∧ x ≤ P.val ω} = ∫ g in B, W t g x ∂ν := by
        exact (eq {ω | P.pat ω ∈ B ∧ x ≤ P.val ω} ((hP.2.2.1 hB).inter (measurableSet_le measurable_const hP.2.1))).trans ((hD t ht x).2.2 B hB)
      have h := conditional_demand_at_measurable_cutoff μ ν P.pat P.val hP.2.2.1 hP.2.1
        (W t) (fun x => (hD t ht x).1.mul (hdens t ht).1) H
        (aeE.mono fun g hg x => bounded g hg x t ht) rect z' hz' (fun _ => le_max_right ..)
        (aeE.mono fun g hg => by
          have a := (hreg g hg t ht).2.2.1.differentiableAt
            (isOpen_Ioo.mem_nhds (hzI g (hE hg)).2)
          rw [ze g (hE hg)]
          exact a.continuousAt.mul continuousAt_const)
      have ee : (fun g => W t g (z' g)) =ᵐ[ν] (fun g => W t g (z g)) :=
        aeE.mono fun g hg => congrArg (W t g) (ze g (hE hg))
      refine ⟨h.1.congr ee, ?_⟩
      refine Eq.trans ?_ (h.2.trans (integral_congr_ae ee))
      refine Eq.trans ?_ (eq {ω | z' (P.pat ω) ≤ P.val ω} (measurableSet_le (hz'.comp hP.2.2.1) hP.2.1)).symm
      apply congrArg P.μ.real;ext ω
      change (P.arr ω = t ∧ z (P.pat ω) ≤ P.val ω) ↔ (P.arr ω = t ∧ z' (P.pat ω) ≤ P.val ω)
      rw [ze _ ⟨(hP.2.2.2.2.2.2.2 ω).1,(hΓ.2 ω).le⟩]
    let f T g := cesaro (fun t => W t g (z g)) T
    have meas (T : ℕ) : AEStronglyMeasurable (f T) ν :=
      aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ (fun t ht => (elem t (Finset.mem_Icc.mp ht).1).1))
    have bl (n) : ∀ᵐ g ∂ν, ‖f n g‖ ≤ H := aeE.mono fun g hg => mean_bound _ _ hH.le (bounded g hg _) n
    have ll : ∀ᵐ g ∂ν, Tendsto (fun n => f n g) atTop (𝓝 (F g (z g))) := aeE.mono fun g hg => limit g hg _
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ meas ll,?_⟩
    apply (tendsto_integral_of_dominated_convergence (fun _ => H) meas (integrable_const H) bl ll).congr
    intro T
    unfold f cesaro
    rw [integral_const_mul,integral_finsetSum]
    · exact congrArg _ (Finset.sum_congr rfl (fun t ht => (elem t (Finset.mem_Icc.mp ht).1).2.symm))
    · intro t ht
      have ht' := (Finset.mem_Icc.mp ht).1
      exact (integrable_const H).mono' (elem t ht').1 (aeE.mono fun g hg => bounded g hg _ t ht')
