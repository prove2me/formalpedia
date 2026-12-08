-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_activity_scale_renewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:42:31.898202+00:00
-- url     : https://prove2.me/submissions/272493bf-1da4-4028-a6fa-139d107a211c

import Theorems.hex_0d.hex_b1.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_sum_integral
import Theorems.hex_11.hex_38.Thm_LoeffenRenaud2010_Bridges_finite_activity_psi_tail_representation
import Theorems.hex_24.hex_93.Thm_LoeffenRenaud2010_Bridges_finite_activity_renewal_kernel_data
import Theorems.hex_6c.hex_83.Thm_LoeffenRenaud2010_lemma22
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hσ : X.σ = 0) (hfinite : X.ν (Iio (0 : ℝ)) < ⊤)
    (hc : 0 < X.drift)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)) :
    ∀ x ≥ (0 : ℝ), X.drift * W x =
      ∑' n : ℕ, LoeffenRenaud2010.renewalPower
        (fun y => (q + LoeffenRenaud2010.jumpTail X.ν y)/X.drift) n x := by
  let c := X.drift
  have hc' : c ≠ 0 := hc.ne'
  let f := fun y => (q + LoeffenRenaud2010.jumpTail X.ν y)/c
  let R := fun x => ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x
  have hn (y : ℝ) : 0 ≤ f y := div_nonneg (add_nonneg hq ENNReal.toReal_nonneg) hc.le
  obtain ⟨hl,hm,⟨M,hM⟩,⟨l₀,hLap⟩⟩ := LoeffenRenaud2010.Bridges.finite_activity_renewal_kernel_data X.ν q c hq hc hfinite hlc
  obtain ⟨z,hz,hzI⟩ := LoeffenRenaud2010.lemma22 f hm hl ⟨M,hM⟩ ⟨l₀,hLap⟩
  have hzp (x : ℝ) (hx : 0 < x) : 0 ≤ z x :=
    hz.elim (fun h => (h x hx).symm.le) (fun h => (h.1 x hx).le)
  have hRP (x : ℝ) (hx : 0 ≤ x) : 0 ≤ R x := by
    rw [show R x = 1 + ∫ y in (0 : ℝ)..x, z y from (hzI x hx).2.2]
    rw [intervalIntegral.integral_of_le hx]
    have H : 0 ≤ ∫ y in Ioc (0 : ℝ) x, z y :=
      setIntegral_nonneg measurableSet_Ioc (fun y hy => hzp y hy.1)
    linarith
  have contR (x : ℝ) (hx : 0 ≤ x) : ContinuousOn R (Icc 0 x) := by
    have H : ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, z t) (Icc 0 x) := by
      simpa only [uIcc_of_le hx] using intervalIntegral.continuousOn_primitive_interval'
        (hzI x hx).2.1 (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 x)
    exact (H.const_add 1).congr (fun y hy => (hzI y hy.1).2.2)
  have hRC : ContinuousOn R (Ici 0) := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hj : Iio (x+1) ∈ 𝓝[Ici (0 : ℝ)] x := nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one x))
    change Tendsto R (𝓝[Ici (0 : ℝ)] x) (𝓝 (R x))
    rw [← nhdsWithin_inter_of_mem hj]
    exact (contR (x+1) (by linarith) x ⟨hx0,by linarith⟩).mono (fun a ha => ⟨ha.2,ha.1.le⟩)
  let b := max l₀ (max 1 (M+1))
  have eqpos : ∀ x > 0, c*W x = R x := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq _ _ b
      ((hW.2.2.1.const_mul c).mono Ioi_subset_Ici_self) (hRC.mono Ioi_subset_Ici_self)
      (fun x hx => mul_nonneg hc.le (hW.2.1 x hx.le)) (fun x hx => hRP x hx.le)
    intro θ hθ
    have hbθ : max 1 (M+1) < θ := (le_max_right _ _).trans_lt hθ
    have hθ0 : 0 < θ := zero_lt_one.trans ((le_max_left _ _).trans_lt hbθ)
    have hMθ : M < θ := (lt_add_one M).trans ((le_max_right _ _).trans_lt hbθ)
    have hθI := hLap θ ((le_max_left _ _).trans_lt hθ)
    let k := ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y
    have hExp : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)) = θ⁻¹ := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hθ0)]; simp [div_eq_mul_inv]
    have hsmall : k < 1 := by
      have hh := setIntegral_mono_on hθI
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ0) 0).const_mul M) measurableSet_Ioi
        (fun y hy => by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM y hy) (Real.exp_nonneg _))
      rw [integral_const_mul,hExp] at hh
      exact hh.trans_lt (by rw [← div_eq_mul_inv]; exact (div_lt_one hθ0).2 hMθ)
    have hTailI : IntegrableOn (fun y => Real.exp (-θ*y)*LoeffenRenaud2010.jumpTail X.ν y) (Ioi 0) := by
      have H := (hθI.const_mul c).sub ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ0) 0).const_mul q)
      apply H.congr
      filter_upwards with y
      dsimp [f]
      field_simp [hc']
      <;> ring
    have hK : k = (q/θ + (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*LoeffenRenaud2010.jumpTail X.ν y))/c := by
      change (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y) = _
      simp_rw [show ∀ y, Real.exp (-θ*y)*f y =
        (q*Real.exp (-θ*y)+Real.exp (-θ*y)*LoeffenRenaud2010.jumpTail X.ν y)/c from
        fun y => by dsimp [f]; ring]
      rw [integral_div,integral_add ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ0) 0).const_mul q)
        hTailI,integral_const_mul,hExp,div_eq_mul_inv q]
    have hψ := LoeffenRenaud2010.Bridges.finite_activity_psi_tail_representation X hσ hfinite θ hθ0
    have hψ' : X.ψ θ-q = c*θ*(1-k) := by
      rw [hψ,hK]
      change θ * (c - _) - q = _
      field_simp [hc',hθ0.ne']
      <;> ring
    have hψpos : 0 < X.ψ θ-q := by rw [hψ']; exact mul_pos (mul_pos hc hθ0) (sub_pos.mpr hsmall)
    obtain ⟨hiW,hTW⟩ := hW.2.2.2.2 θ hθ0.le (sub_pos.mp hψpos)
    obtain ⟨hiR,hTR⟩ := LoeffenRenaud2010.Bridges.tilted_renewal_sum_integral f θ hθ0 (fun y _ => hn y)
      hθI hsmall
    change (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*R x) = (1-k)⁻¹/θ at hTR
    have hiW' : IntegrableOn (fun x => Real.exp (-θ*x)*(c*W x)) (Ioi 0) := by
      simpa only [IntegrableOn,neg_mul,mul_left_comm] using hiW.const_mul c
    refine ⟨hiW',hiR,?_⟩
    change (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*(c*W x)) = _
    simp_rw [mul_left_comm _ c]
    rw [integral_const_mul,show (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*W x) = _ by
      simpa only [neg_mul] using hTW,hTR,hψ']
    field_simp [hc',hθ0.ne',(sub_pos.mpr hsmall).ne'] <;> ring
  intro x hx
  rcases hx.eq_or_lt with he|hx
  · subst x
    have hW0 : Tendsto (fun x => c*W x) (𝓝[>] (0 : ℝ)) (𝓝 (c*W 0)) :=
      ((hW.2.2.1.const_mul c) 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    have hR0 : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) :=
      (hRC 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    have Hright : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), y ∈ Ioi 0 := self_mem_nhdsWithin
    exact tendsto_nhds_unique hW0 (hR0.congr' (Hright.mono (fun y hy => (eqpos y hy).symm)))
  · exact eqpos x hx
