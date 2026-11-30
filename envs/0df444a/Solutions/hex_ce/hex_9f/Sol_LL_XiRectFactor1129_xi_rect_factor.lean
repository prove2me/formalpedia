-- Prove2me | solution 1 for LL_XiRectFactor1129.xi_rect_factor
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T16:04:34.056021+00:00
-- url     : https://prove2.me/submissions/d497ab9c-8ae5-4fe3-92f3-1ca73c3ce182

import Mathlib

open Complex

section -- XiFactorGeneral


open Complex Filter Set Topology
open scoped BigOperators

namespace LL_XiRectFactor1129

private theorem analytic_divisor_eq_nat {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) (htop : analyticOrderAt f z ≠ ⊤) :
    MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, (hf z hz).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt htop]
  simp

private theorem analytic_divisor_support {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfin : ∀ z : ℂ, analyticOrderAt f z ≠ ⊤) :
    z ∈ (MeromorphicOn.divisor f U).support ↔ z ∈ U ∧ f z = 0 := by
  by_cases hz : z ∈ U
  · rw [Function.mem_support, analytic_divisor_eq_nat hf hz (hfin z)]
    simp only [hz, true_and, Nat.cast_ne_zero]
    have he : analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
      have h0 : (analyticOrderNatAt f z : ℕ∞) = 0 ↔ f z ≠ 0 := by
        rw [Nat.cast_analyticOrderNatAt (hfin z), analyticOrderAt_eq_zero]
        simp [hf z hz]
      simpa using h0
    simpa only [not_ne_iff] using not_congr he
  · exact ⟨fun hm => False.elim (hz ((MeromorphicOn.divisor f U).supportWithinDomain hm)),
      fun h => False.elim (hz h.1)⟩

/-- An entire function nonzero at some point admits exact finite zero
factorization on an open neighborhood of any compact subset. -/
theorem entire_compact_zero_factorization {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∃ z : ℂ, f z ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ Z : Finset ℂ, (∀ z : ℂ, z ∈ Z ↔ z ∈ K ∧ f z = 0) ∧
      ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
          ∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  classical
  have ha (z : ℂ) : AnalyticAt ℂ f z := hf.analyticAt z
  obtain ⟨w, hw⟩ := hn
  have hw0 : analyticOrderAt f w = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hw)
  have hfin (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
    (show AnalyticOnNhd ℂ f univ from fun z _ => ha z).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ w) (mem_univ z) (by simp [hw0])
  let D := MeromorphicOn.divisor f univ
  let U := (D.support \ K)ᶜ
  have hU : IsOpen U :=
    (isClosed_of_subset_discrete_closed (sdiff_subset : D.support \ K ⊆ D.support)
      D.discreteSupport (D.closedSupport isClosed_univ)).isOpen_compl
  have hKU : K ⊆ U := fun z hz hz' => hz'.2 hz
  have haU : AnalyticOnNhd ℂ f U := fun z _ => ha z
  have haK : AnalyticOnNhd ℂ f K := fun z _ => ha z
  have hzeros (z : ℂ) : z ∈ (MeromorphicOn.divisor f U).support ↔ z ∈ K ∧ f z = 0 := by
    rw [analytic_divisor_support haU hfin]
    constructor
    · rintro ⟨hz,hfz⟩
      refine ⟨?_,hfz⟩
      by_contra hzK
      exact hz ⟨(analytic_divisor_support (fun z _ => ha z) hfin).mpr ⟨mem_univ z,hfz⟩,hzK⟩
    · exact fun h => ⟨hKU h.1,h.2⟩
  have hDfin : (MeromorphicOn.divisor f U).support.Finite :=
    ((MeromorphicOn.divisor f K).finiteSupport hK).subset fun z hz =>
      (analytic_divisor_support haK hfin).mpr ((hzeros z).mp hz)
  let Z := hDfin.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ K ∧ f z = 0 := by
    simpa only [Z,Set.Finite.mem_toFinset] using hzeros z
  obtain ⟨g,hg,hg0,he⟩ := haU.meromorphicOn.extract_zeros_poles
    (fun z => by rw [(ha z).meromorphicOrderAt_eq]; simpa using hfin z) hDfin
  have hprod : (∏ᶠ u : ℂ, (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) =
      (fun x : ℂ => ∏ u ∈ Z, (x - u) ^ analyticOrderNatAt f u) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := Z) _ (by
      intro u hu
      have hD : MeromorphicOn.divisor f U u ≠ 0 := by
        intro h
        exact hu (by simp [h])
      exact (Set.Finite.mem_toFinset hDfin).mpr hD)]
    ext x
    rw [Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro u hu
    rw [Pi.pow_apply,analytic_divisor_eq_nat haU (hKU ((hZ u).mp hu).1) (hfin u)]
    simp
  rw [hprod] at he
  refine ⟨Z,hZ,U,hU,hKU,g,hg.differentiableOn,fun x hx => hg0 ⟨x,hx⟩,?_⟩
  intro x hx
  have he' : f =ᶠ[𝓝[≠] x] (fun y => (∏ u ∈ Z, (y-u) ^ analyticOrderNatAt f u) * g y) := by
    have hsub : 𝓝[≠] x ≤ codiscreteWithin U := by
      have h : 𝓝[U \ {x}] x ≤ codiscreteWithin U :=
        le_iSup_of_le x (le_iSup (fun _ : x ∈ U => 𝓝[U \ {x}] x) hx)
      rwa [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))] at h
    simpa only [smul_eq_mul, Pi.mul_def] using he.filter_mono hsub
  have hcont : ContinuousAt (fun y : ℂ => (∏ u ∈ Z, (y-u) ^ analyticOrderNatAt f u) * g y) x := by
    have hcg := (hg x hx).continuousAt
    fun_prop
  exact tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm)

end LL_XiRectFactor1129

end

section -- XiCore


open Complex Filter Set Topology
open scoped BigOperators

namespace LL_XiRectFactor1129

noncomputable def entireXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem differentiable_entireXi : Differentiable ℂ entireXi := by
  unfold entireXi
  have h := differentiable_completedZeta₀
  fun_prop

@[simp] theorem entireXi_zero : entireXi 0 = 1 / 2 := by simp [entireXi]
@[simp] theorem entireXi_one : entireXi 1 = 1 / 2 := by simp [entireXi]

theorem entireXi_one_sub (s : ℂ) : entireXi (1 - s) = entireXi s := by
  simp only [entireXi, completedRiemannZeta₀_one_sub]
  ring

private theorem gammaR_ne_zero_above_neg_two {s : ℂ} (hs : -2 < s.re) (hs₀ : s ≠ 0) :
    Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp h
  cases n with
  | zero => exact hs₀ (by simpa using hn)
  | succ n =>
    rw [hn] at hs
    push_cast at hs
    simp at hs
    linarith

private theorem entireXi_eq_completed {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    entireXi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  unfold entireXi
  rw [completedRiemannZeta_eq]
  have h₁ : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  have h₂ : 1 - s ≠ 0 := sub_ne_zero.mpr hs₁.symm
  field_simp
  <;> ring

theorem entireXi_eq_gamma_mul_zeta {s : ℂ} (hre : -2 < s.re) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    entireXi s = (s * (s - 1) / 2 * Gammaℝ s) * riemannZeta s := by
  rw [entireXi_eq_completed hs₀ hs₁,riemannZeta_def_of_ne_zero hs₀]
  rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (gammaR_ne_zero_above_neg_two hre hs₀)]

theorem entireXi_zero_iff_of_in_strip {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    entireXi s = 0 ↔ riemannZeta s = 0 := by
  have h₀ : s ≠ 0 := by intro h; simp [h] at hl
  have h₁ : s ≠ 1 := by intro h; simp [h] at hr
  rw [entireXi_eq_gamma_mul_zeta (by linarith) h₀ h₁]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (div_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr h₁)) two_ne_zero)
      (Gammaℝ_ne_zero_of_re_pos hl)), fun h => by rw [h,mul_zero]⟩

theorem entireXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : entireXi s ≠ 0 := by
  by_cases hs₁ : s = 1
  · simp [hs₁]
  · have hs₀ : s ≠ 0 := by intro he; norm_num [he] at hs
    rw [entireXi_eq_gamma_mul_zeta (by linarith) hs₀ hs₁]
    exact mul_ne_zero
      (mul_ne_zero (div_ne_zero (mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁)) two_ne_zero)
        (Gammaℝ_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_le_re hs)

theorem entireXi_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : entireXi s ≠ 0 := by
  rw [← entireXi_one_sub]
  exact entireXi_ne_zero_of_one_le_re (by simpa using hs)

private theorem differentiableOn_GammaR_re_pos :
    DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hg : DifferentiableAt ℂ Gamma (z / 2) := by
    refine differentiableAt_Gamma _ (fun n he => ?_)
    have h := congrArg Complex.re he
    simp [div_ofNat_re] at h
    linarith
  have he : DifferentiableAt ℂ (fun z : ℂ => -(z / 2)) z := by fun_prop
  have hπ := he.const_cpow (c := (Real.pi : ℂ)) (Or.inl (by simp [Real.pi_ne_zero]))
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / 2) z := by fun_prop
  apply DifferentiableAt.differentiableWithinAt
  unfold Gammaℝ
  simpa only [Function.comp_def, neg_div] using hπ.fun_mul (hg.comp z hdiv)

theorem entireXi_order_eq_zeta {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    analyticOrderNatAt entireXi s = analyticOrderNatAt riemannZeta s := by
  let G := fun z : ℂ => z * (z - 1) / 2 * Gammaℝ z
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG : AnalyticAt ℂ G s := by
    have hΓ := differentiableOn_GammaR_re_pos.analyticOnNhd hOpen s hl
    have hpoly : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) / 2) s := by fun_prop
    exact hpoly.mul hΓ
  have hs₀ : s ≠ 0 := by intro he; simp [he] at hl
  have hs₁ : s ≠ 1 := by intro he; simp [he] at hr
  have hG0 : G s ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁)) two_ne_zero)
      (Gammaℝ_ne_zero_of_re_pos hl)
  have hEq : entireXi =ᶠ[𝓝 s] (G * riemannZeta) := by
    have hR : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
    filter_upwards [hOpen.mem_nhds hl,hR.mem_nhds hr] with z hz₁ hz₂
    change 0 < z.re at hz₁
    change z.re < 1 at hz₂
    have h₀ : z ≠ 0 := by intro he; simp [he] at hz₁
    have h₁ : z ≠ 1 := by intro he; simp [he] at hz₂
    exact entireXi_eq_gamma_mul_zeta (by linarith) h₀ h₁
  have hOrder := analyticOrderAt_congr hEq
  rw [analyticOrderAt_mul hG (analyticOn_riemannZeta s hs₁),
    analyticOrderAt_eq_zero.mpr (Or.inr hG0),zero_add] at hOrder
  exact congrArg ENat.toNat hOrder

end LL_XiRectFactor1129

end

section -- XiTheta


open Complex Set MeasureTheory HurwitzZeta

namespace LL_XiRectFactor1129

private theorem theta_bound {t : ℝ} (ht : 0 < t) :
    0 ≤ cosKernel 0 t - 1 ∧ cosKernel 0 t - 1 ≤ 1 / t := by
  let q := Real.exp (-Real.pi * t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])
  have hθ : HasSum (fun n : ℕ => 2 * Real.exp (-Real.pi * ((n : ℝ) + 1)^2 * t))
      (cosKernel 0 t - 1) := by
    simpa using hasSum_nat_cosKernel₀ (0 : ℝ) ht
  have hg : HasSum (fun n : ℕ => 2 * q^(n+1)) (2*q*(1-q)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left (2*q)).congr_fun ?_
    intro n
    rw [pow_succ]
    ring
  refine ⟨by rw [← hθ.tsum_eq]; exact tsum_nonneg (fun _ => by positivity), ?_⟩
  calc
    cosKernel 0 t - 1 ≤ 2*q*(1-q)⁻¹ := by
      rw [← hθ.tsum_eq, ← hg.tsum_eq]
      apply hθ.summable.tsum_le_tsum _ hg.summable
      intro n
      gcongr 2 * ?_
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      have h : (n : ℝ) ≤ ((n : ℝ)+1)*(n+1) - 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
      nlinarith [mul_nonneg (mul_pos Real.pi_pos ht).le (show 0 ≤ ((n : ℝ)+1)^2-((n : ℝ)+1) by nlinarith)]
    _ = 2 / (Real.exp (Real.pi*t)-1) := by
      have heu : 1 < Real.exp (Real.pi*t) := Real.one_lt_exp_iff.mpr (by positivity)
      have hn : Real.exp (Real.pi*t) ≠ 0 := Real.exp_ne_zero _
      have hd : Real.exp (Real.pi*t) - 1 ≠ 0 := sub_ne_zero.mpr heu.ne'
      simp only [q, neg_mul, Real.exp_neg]
      field_simp
      <;> ring
    _ ≤ 1 / t := by
      have hpi : 2 * t ≤ Real.pi*t := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) ht.le
      have h := Real.add_one_le_exp (Real.pi*t)
      have he : 0 < Real.exp (Real.pi*t)-1 := by linarith
      exact (div_le_div_iff₀ he ht).mpr (by linarith)

private noncomputable abbrev zetaPair := hurwitzEvenFEPair (0 : UnitAddCircle)

private theorem theta_tail {t : ℝ} (ht : 1 < t) :
    ‖zetaPair.f_modif t‖ ≤ 1/t := by
  have h : t ∉ Ioo (0 : ℝ) 1 := by simp [not_lt.mpr ht.le]
  have he : zetaPair.f_modif t = ((cosKernel 0 t - 1 : ℝ) : ℂ) := by
    rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr ht),
      indicator_of_notMem h, add_zero]
    simp [hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (theta_bound (by linarith)).1]
  exact (theta_bound (by linarith)).2

private theorem theta_head {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖zetaPair.f_modif t‖ ≤ t ^ (1/2 : ℝ) := by
  rcases ht1.eq_or_lt with rfl | h
  · simp [WeakFEPair.f_modif]
  let u := 1 / t
  have hu : 0 < u := by positivity
  have hu1 : 1 < u := (lt_div_iff₀ ht).mpr (by simpa using h)
  have hut : 1 / u = t := by simp [u]
  have hno : u ∉ Ioo (0 : ℝ) 1 := by simp [not_lt.mpr hu1.le]
  have hfg : zetaPair.g_modif u = zetaPair.f_modif u := by
    rw [WeakFEPair.g_modif, WeakFEPair.f_modif]
    simp [indicator_of_mem (mem_Ioi.mpr hu1), indicator_of_notMem hno,
      hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero]
  have hfe := zetaPair.hf_modif_FE u hu
  change zetaPair.f_modif (1/u) = ((1 : ℂ) * ((u^(1/2:ℝ) : ℝ) : ℂ)) • zetaPair.g_modif u at hfe
  rw [hut,hfg] at hfe
  rw [hfe,one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hu.le _)]
  calc
    u^(1/2:ℝ) * ‖zetaPair.f_modif u‖ ≤ u^(1/2:ℝ) * (1/u) := by
      gcongr
      exact theta_tail hu1
    _ = u^(1/2:ℝ) / u := by ring
    _ = u^(1/2-1:ℝ) := (Real.rpow_sub_one hu.ne' _).symm
    _ = t^(1/2:ℝ) := by
      have hh : u⁻¹ = t := by simpa [one_div] using hut
      rw [← hh, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
      congr 1
      norm_num

theorem completedZeta₀_real_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖completedRiemannZeta₀ (x : ℂ)‖ ≤ 2 := by
  let s : ℂ := (x : ℂ) / 2
  let a : ℝ := x / 2 - 1
  let ψ := fun t : ℝ => (t : ℂ) ^ (s - 1) • zetaPair.f_modif t
  let g := fun t : ℝ => ‖ψ t‖
  have hψ : IntegrableOn ψ (Ioi (0:ℝ)) := by
    exact (zetaPair.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hg : IntegrableOn g (Ioi (0:ℝ)) := hψ.norm
  have hL : IntegrableOn g (Ioc (0:ℝ) 1) := hg.mono_set Ioc_subset_Ioi_self
  have hR : IntegrableOn g (Ioi (1:ℝ)) := hg.mono_set (Ioi_subset_Ioi zero_le_one)
  have hLpow : IntegrableOn (fun t : ℝ => t^(-(1/2):ℝ)) (Ioc (0:ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hRpow : IntegrableOn (fun t : ℝ => t^(-(3/2):ℝ)) (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hnorm {t : ℝ} (ht : 0 < t) : g t = t^a * ‖zetaPair.f_modif t‖ := by
    dsimp only [g,ψ]
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have he : (s - 1).re = a := by simp [s, a, Complex.div_ofNat_re]
    rw [he]
  have hLle : ∫ t in Ioc (0:ℝ) 1, g t ≤ 2 := by
    calc
      _ ≤ ∫ t in Ioc (0:ℝ) 1, t^(-(1/2):ℝ) := by
        apply setIntegral_mono_on hL hLpow measurableSet_Ioc
        intro t ht
        rw [hnorm ht.1]
        calc
          _ ≤ t^a * t^(1/2:ℝ) := mul_le_mul_of_nonneg_left (theta_head ht.1 ht.2) (Real.rpow_nonneg ht.1.le _)
          _ = t^(a+1/2:ℝ) := (Real.rpow_add ht.1 _ _).symm
          _ ≤ t^(-(1/2):ℝ) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by dsimp [a]; linarith)
      _ = 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow]
        · norm_num
        · left
          norm_num
  have hRle : ∫ t in Ioi (1:ℝ), g t ≤ 2 := by
    calc
      _ ≤ ∫ t in Ioi (1:ℝ), t^(-(3/2):ℝ) := by
        apply setIntegral_mono_on hR hRpow measurableSet_Ioi
        intro t ht
        have ht1 : 1 < t := ht
        have ht0 : 0 < t := by linarith
        rw [hnorm ht0]
        calc
          _ ≤ t^a * (1/t) := mul_le_mul_of_nonneg_left (theta_tail ht1) (Real.rpow_nonneg ht0.le _)
          _ = t^(a-1:ℝ) := by
            simpa only [div_eq_mul_inv,one_mul] using (Real.rpow_sub_one ht0.ne' a).symm
          _ ≤ t^(-(3/2):ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (by dsimp [a]; linarith)
      _ = 2 := by rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]
    exact fun _ h h' => (not_lt_of_ge h.2) h'
  have hvalue : completedRiemannZeta₀ (x : ℂ) = (∫ t in Ioi (0:ℝ), ψ t) / 2 := rfl
  have hnormI : ‖∫ t in Ioi (0:ℝ), ψ t‖ ≤ ∫ t in Ioi (0:ℝ), g t :=
    norm_integral_le_integral_norm ψ
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)),
    setIntegral_union hd measurableSet_Ioi hL hR,
    Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))] at hnormI
  rw [hvalue, norm_div]
  norm_num
  linarith

theorem entireXi_ne_zero_of_real {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : entireXi (x : ℂ) ≠ 0 := by
  intro h
  have he : (x:ℂ)*((x:ℂ)-1)*completedRiemannZeta₀ (x:ℂ) = -1 := by
    have h' := (div_eq_zero_iff.mp (show (_ + 1)/2 = (0:ℂ) from h)).resolve_right two_ne_zero
    exact eq_neg_of_add_eq_zero_left h'
  have hp : ‖(x:ℂ)*((x:ℂ)-1)‖ ≤ 1/4 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real]
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx (by linarith))]
    nlinarith [sq_nonneg (x - 1/2)]
  have hq := completedZeta₀_real_bound hx hx1
  have hm := mul_le_mul hp hq (norm_nonneg _) (by norm_num)
  have hn := congrArg norm he
  rw [norm_mul, norm_neg, norm_one] at hn
  linarith

end LL_XiRectFactor1129

end

section -- XiRectangle


open Complex Set
open scoped BigOperators

namespace LL_XiRectFactor1129
theorem xi_rect_checked {T : ℝ} (_hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            (fun s : ℂ => s * (s - 1) / 2 *
              (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s =
              (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  classical
  let K := Icc (-1:ℝ) 2 ×ℂ Icc 0 T
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Z,hZ,U,hU,hKU,h,hd,hn,he⟩ := entire_compact_zero_factorization
    differentiable_entireXi ⟨0,by simp⟩ K hK
  have hZ' (ρ : ℂ) : ρ ∈ Z ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T := by
    rw [hZ]
    constructor
    · rintro ⟨hρ,hzero⟩
      have him : 0 ≤ ρ.im ∧ ρ.im ≤ T := hρ.2
      have hL : 0 < ρ.re := lt_of_not_ge (fun hl => entireXi_ne_zero_of_re_nonpos hl hzero)
      have hR : ρ.re < 1 := lt_of_not_ge (fun hr => entireXi_ne_zero_of_one_le_re hr hzero)
      have hz := (entireXi_zero_iff_of_in_strip hL hR).mp hzero
      refine ⟨hz,hL,hR,lt_of_le_of_ne him.1 ?_,lt_of_le_of_ne him.2 (hord ρ hz hL hR)⟩
      intro himzero
      have hreal : (ρ.re : ℂ) = ρ := by
        apply Complex.ext
        · simp
        · simpa using himzero
      apply entireXi_ne_zero_of_real hL.le hR.le
      rwa [hreal]
    · rintro ⟨hz,hL,hR,hb,ht⟩
      exact ⟨⟨⟨by linarith, by linarith⟩,⟨hb.le,ht.le⟩⟩,
        (entireXi_zero_iff_of_in_strip hL hR).mpr hz⟩
  let V := U ∩ {s : ℂ | -2 < s.re}
  refine ⟨Z,hZ',V,hU.inter (isOpen_lt continuous_const continuous_re),?_,
    h, hd.mono inter_subset_left, fun s hs => hn s hs.1, ?_⟩
  · intro s hl hr hb ht
    exact ⟨hKU ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩, by change -2 < s.re; linarith⟩
  · intro s hs hs₀ hs₁
    have hxi := entireXi_eq_gamma_mul_zeta hs.2 hs₀ hs₁
    rw [Gammaℝ_def] at hxi
    have hp : (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt entireXi ρ) =
        (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) := by
      apply Finset.prod_congr rfl
      intro ρ hρ
      obtain ⟨_,hl,hr,_,_⟩ := (hZ' ρ).mp hρ
      rw [entireXi_order_eq_zeta hl hr]
    simp only
    simpa only [mul_assoc] using hxi.symm.trans ((he s hs.1).trans (congrArg (· * h s) hp))

end LL_XiRectFactor1129

end

namespace LL_XiRectFactor1129
theorem _root_.solution {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            (fun s : ℂ => s * (s - 1) / 2 *
              (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s =
              (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := xi_rect_checked hT hord
end LL_XiRectFactor1129
