-- Prove2me | solution 1 for GMCPBandit.Regret.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:00:35.564157+00:00
-- url     : https://prove2.me/submissions/8ca94329-fcd9-4e5c-b40d-219140c8b3e7

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_cf.hex_c2.Thm_GMCPBandit_Regret_random_sample_gradient_bound
import Theorems.hex_2b.hex_ff.Thm_GMCPBandit_Regret_random_sample_hessian_entry
import Theorems.hex_f0.hex_a8.Thm_GMCPBandit_Regret_prop4_event_error
import Theorems.hex_d2.hex_da.Thm_GMCPBandit_Regret_random_sample_size_lower
import Theorems.hex_d9.hex_92.Thm_GMCPBandit_Regret_l1_ball_net

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

private lemma p4_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma p4_measurable_meanFn {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ}
    (hglm : IsGLMFamily ν g Rmax) : Measurable (meanFn ν g) := by
  have := p4_sfinite hglm
  have hm : Measurable (Function.uncurry fun (η r : ℝ) => r * g r η) :=
    measurable_snd.mul (hglm.measurable_g.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

private lemma p4_measurableSet_optRegion {d K : ℕ} {𝒳 : Set (Fin d → ℝ)} {ν : Measure ℝ}
    {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) (h𝒳 : MeasurableSet 𝒳)
    (β : Fin K → Fin d → ℝ) (h : ℝ) (k : Fin K) : MeasurableSet (optRegion 𝒳 ν g β h k) := by
  have hmf := p4_measurable_meanFn hglm
  have hj : ∀ j : Fin K, Measurable (fun x : Fin d → ℝ => meanFn ν g (x ⬝ᵥ β j)) := fun j =>
    hmf.comp (continuous_id.dotProduct continuous_const).measurable
  have hmax : Measurable (fun x => maxOther ν g β x k) := by
    unfold maxOther
    exact Measurable.iSup fun j => hj j.1
  exact h𝒳.inter (measurableSet_lt (hmax.add_const h) (hj k))

private lemma p4_harmonic (T : ℕ) : ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

private lemma p4_msum {K : ℕ} (hK : 0 < K) (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) :
    ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ t0 / K * (1 + Real.log T) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  calc ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ ∑ s ∈ Finset.Icc 1 T, t0 / K * (1 / (s : ℝ)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [div_le_iff₀ hKr]
        calc min 1 (t0 / s) ≤ t0 / s := min_le_right _ _
          _ = t0 / K * (1 / s) * K := by field_simp
    _ = t0 / K * ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ t0 / K * (1 + Real.log T) :=
        mul_le_mul_of_nonneg_left (p4_harmonic T) (by positivity)

private lemma p4_exp (δ M C0 L : ℝ) (hδ : 0 < δ) (hM : 0 < M) (hC0 : 0 < C0) (hL : 0 < L)
    (h : 2048 * M ^ 2 / δ ^ 2 ≤ C0) :
    Real.exp (-((δ * (C0 * L / 4)) ^ 2 / (16 * (4 * C0 * L) * M ^ 2))) ≤ Real.exp (-(2 * L)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  have : 0 ≤ C0 * L ^ 2 / 16 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h this]

private lemma p4_expL (x : ℝ) (hx : 0 < x) : Real.exp (-(2 * Real.log x)) = 1 / x ^ 2 := by
  rw [Real.exp_neg, show 2 * Real.log x = Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity), one_div]

private lemma p4_reindex (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin S.card, f (S.orderEmbOfFin rfl j) = ∑ s ∈ S, f s := by
  conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  rfl

private lemma p4_TC0 (C0 : ℝ) (K : ℕ) (hK : 2 ≤ K) (hC0 : 1 ≤ C0) (T : ℕ)
    (hT1 : (2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1 ≤ (T : ℝ)) : C0 ≤ (T : ℝ) + 1 := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)] at hT1
  have h1 : 4 * C0 ≤ 2 * C0 * K + 1 := by nlinarith
  have h16 : 16 * C0 ^ 2 ≤ (2 * C0 * K + 1) ^ 2 := by nlinarith
  have he9 : Real.exp 1 ^ 2 < 9 := by nlinarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h2 : 16 * C0 ^ 2 ≤ 9 * ((T : ℝ) + 1) := by nlinarith
  nlinarith

private lemma p4_L (T : ℕ) (heT : Real.exp 1 ≤ (T : ℝ)) : 1 ≤ Real.log ((T : ℝ) + 1) := by
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have := Real.log_le_log he0 (by linarith : Real.exp 1 ≤ (T : ℝ) + 1)
  rwa [Real.log_exp] at this

private lemma p4_m (C0 : ℝ) (hC0 : 0 < C0) (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (heT : Real.exp 1 ≤ (T : ℝ)) :
    ∑ s ∈ Finset.Icc 1 T, min 1 (2 * C0 * K / s) / K ≤ 4 * C0 * Real.log ((T : ℝ) + 1) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine (p4_msum (by omega) (2 * C0 * K) (by positivity) T).trans ?_
  have hL1 := p4_L T heT
  have hlogT : Real.log T ≤ Real.log ((T : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have : 2 * C0 * K / K = 2 * C0 := by field_simp
  rw [this]; nlinarith

private lemma p4_grad_union {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ) (C0 δG : ℝ) (hC0 : 0 < C0)
    (hL0 : 0 < Real.log ((T : ℝ) + 1))
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ 4 * C0 * Real.log ((T : ℝ) + 1))
    (hδG : 0 < δG) (hδGM : δG ≤ σ * xmax) (hC0G : 2048 * (σ * xmax) ^ 2 / δG ^ 2 ≤ C0)
    (h2d : 2 * (d : ℝ) ≤ (T : ℝ) + 1) :
    P.real (⋃ i : Fin d, {ω | δG * (C0 * Real.log ((T : ℝ) + 1) / 4) ≤
      |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i|}) ≤
      1 / ((T : ℝ) + 1) := by
  set L := Real.log ((T : ℝ) + 1) with hL
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  have hMG0 : 0 < σ * xmax := lt_of_lt_of_le hδG hδGM
  have hexpT : Real.exp (-(2 * L)) = 1 / ((T : ℝ) + 1) ^ 2 := p4_expL _ hT0
  have hEgP : ∀ i : Fin d, P.real {ω | δG * (C0 * L / 4) ≤
      |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i|} ≤
      2 * (1 / ((T : ℝ) + 1) ^ 2) := by
    intro i
    have hτm : δG * (C0 * L / 4) ≤ 4 * (4 * C0 * L) * (σ * xmax) := by
      have h2 : 0 ≤ C0 * L / 4 := by positivity
      have := mul_le_mul_of_nonneg_right hδGM h2
      nlinarith
    have := random_sample_gradient_bound P 𝒳 PX ν g β xmax s Rmax βmin b σ σ2 σ3 X R V A hglm hprim
      hA1 hA5 k t0 ht0 T (4 * C0 * L) hm _ (by positivity) hτm i
    refine this.trans ?_
    rw [← hexpT]
    have := p4_exp δG (σ * xmax) C0 L hδG hMG0 hC0 hL0 hC0G
    linarith
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hEgP i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (d : ℝ) * (2 * (1 / ((T : ℝ) + 1) ^ 2)) = 2 * d / ((T : ℝ) + 1) ^ 2 by ring,
    div_le_div_iff₀ (by positivity) hT0]
  nlinarith

private lemma p4_hess_union {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (hU : MeasurableSet (optRegion 𝒳 ν g β h k)) (N : Finset (Fin d → ℝ))
    (hN : ∀ ξ' ∈ N, l1 ξ' ≤ b) (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ) (C0 δH : ℝ) (hC0 : 0 < C0)
    (hL0 : 0 < Real.log ((T : ℝ) + 1))
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ 4 * C0 * Real.log ((T : ℝ) + 1))
    (hδH : 0 < δH) (hδHM : δH ≤ σ2 * xmax ^ 2) (hC0H : 2048 * (σ2 * xmax ^ 2) ^ 2 / δH ^ 2 ≤ C0)
    (h2N : 2 * (N.card : ℝ) * (d : ℝ) ^ 2 ≤ (T : ℝ) + 1) :
    P.real (⋃ ξ' ∈ N, ⋃ i : Fin d, ⋃ l : Fin d, {ω | δH * (C0 * Real.log ((T : ℝ) + 1) / 4) ≤
      |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)|}) ≤
      1 / ((T : ℝ) + 1) := by
  set L := Real.log ((T : ℝ) + 1) with hL
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  have hMH0 : 0 < σ2 * xmax ^ 2 := lt_of_lt_of_le hδH hδHM
  have hexpT : Real.exp (-(2 * L)) = 1 / ((T : ℝ) + 1) ^ 2 := p4_expL _ hT0
  have hEhP : ∀ ξ' ∈ N, ∀ i l : Fin d, P.real {ω | δH * (C0 * L / 4) ≤
      |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)|} ≤
      2 * (1 / ((T : ℝ) + 1) ^ 2) := by
    intro ξ' hξ' i l
    have hτm : δH * (C0 * L / 4) ≤ 4 * (4 * C0 * L) * (σ2 * xmax ^ 2) := by
      have h2 : 0 ≤ C0 * L / 4 := by positivity
      have := mul_le_mul_of_nonneg_right hδHM h2
      nlinarith
    have := random_sample_hessian_entry P 𝒳 PX ν g β xmax s Rmax βmin b h σ σ2 σ3 X R V A hglm
      hprim hA1 hA5 k hU ξ' (hN ξ' hξ') i l t0 ht0 T (4 * C0 * L) hm _ (by positivity) hτm
    refine this.trans ?_
    rw [← hexpT]
    have := p4_exp δH (σ2 * xmax ^ 2) C0 L hδH hMH0 hC0 hL0 hC0H
    linarith
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hstep : ∀ ξ' ∈ N, P.real (⋃ i : Fin d, ⋃ l : Fin d, {ω | δH * (C0 * L / 4) ≤
      |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)|}) ≤
      (d : ℝ) * ((d : ℝ) * (2 * (1 / ((T : ℝ) + 1) ^ 2))) := by
    intro ξ' hξ'
    set E : Fin d → Fin d → Set Ω := fun i l => {ω | δH * (C0 * L / 4) ≤
      |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)|} with hE
    have hi : ∀ i, P.real (⋃ l, E i l) ≤ (d : ℝ) * (2 * (1 / ((T : ℝ) + 1) ^ 2)) := by
      intro i
      refine (measureReal_iUnion_fintype_le _).trans ?_
      refine (Finset.sum_le_sum fun l _ => hEhP ξ' hξ' i l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [show (N.card : ℝ) * ((d : ℝ) * ((d : ℝ) * (2 * (1 / ((T : ℝ) + 1) ^ 2)))) =
      2 * (N.card : ℝ) * (d : ℝ) ^ 2 / ((T : ℝ) + 1) ^ 2 by ring,
    div_le_div_iff₀ (by positivity) hT0]
  nlinarith

private lemma p4_good {Ω : Type*} {d K : ℕ} (hd : 1 ≤ d) (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar κ σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar)
    (hA4 : A4 𝒳 PX ν g β Ko h s b κ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hdom : ∀ t, 1 ≤ t → ∀ ω, X t ω ∈ 𝒳) (hrew : ∀ t, 1 ≤ t → ∀ ω k, |R t ω k| ≤ Rmax)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (k : Fin K) (hk : k ∈ Ko)
    (t0 C5 a : ℝ) (T : ℕ) (hC5 : 0 < C5) (hca : 15 ≤ pstar * κ / (4 * s) * a)
    (N : Finset (Fin d → ℝ)) (hN : ∀ ξ' ∈ N, l1 ξ' ≤ b)
    (hnet : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b →
      ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ pstar * κ / (64 * s * σ3 * xmax ^ 3))
    (nlow δG δH : ℝ) (hnlow : 0 < nlow) (hδG0 : 0 ≤ δG) (hδG : δG ≤ C5 / 4) (hδH0 : 0 ≤ δH)
    (hδH : δH ≤ pstar * κ / (64 * s)) (hL1 : 1 ≤ Real.log ((T : ℝ) + 1)) (ω : Ω)
    (hω : nlow ≤ ((randomSet t0 (fun s => V s ω) (fun s => A s ω) k T).card : ℝ))
    (h1 : ∀ i : Fin d, |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i| < δG * nlow)
    (h2 : ∀ ξ' ∈ N, ∀ i l : Fin d, |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)| < δH * nlow) :
    l1 (betaRandom sel t0 C5 a X R V A k T ω - β k) ≤
      20 * s * (C5 * Real.sqrt (1 + Real.log d)) / (pstar * κ) := by
  classical
  have hs : 0 < s := hA1.2.1
  have hpstar : 0 < pstar := hA3.2.1
  have hκ : 0 < κ := hA4.1
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hdr
  set U := optRegion 𝒳 ν g β h k with hU_def
  set Sω := randomSet t0 (fun s => V s ω) (fun s => A s ω) k T with hSω
  set n := Sω.card with hn_def
  have hnpos_r : (0 : ℝ) < n := lt_of_lt_of_le hnlow hω
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos_r
  have hne : Sω ≠ ∅ := by
    intro he
    have : n = 0 := by rw [hn_def, he]; rfl
    omega
  have hmem1 : ∀ s ∈ Sω, 1 ≤ s := by
    intro s hs
    rw [hSω] at hs; unfold randomSet at hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    exact hs.1.1
  set e := Sω.orderEmbOfFin rfl with he_def
  set D : Fin n → (Fin d → ℝ) × ℝ := fun j => (X (e j) ω, R (e j) ω k) with hD
  have he1 : ∀ j, 1 ≤ e j := fun j => hmem1 _ (Sω.orderEmbOfFin_mem rfl j)
  have hD𝒳 : ∀ j, (D j).1 ∈ 𝒳 := fun j => hdom _ (he1 j) ω
  have hDr : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax := fun j => abs_le.mp (hrew _ (he1 j) ω k)
  set lam := lam1 C5 d T with hlam_def
  have hsq1 : 1 ≤ Real.sqrt (1 + Real.log d / Real.log ((T : ℝ) + 1)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 0 ≤ Real.log d / Real.log ((T : ℝ) + 1) := by positivity
    linarith
  have hlam_lo : C5 ≤ lam := by
    rw [hlam_def, lam1]
    calc C5 = C5 * 1 := by ring
      _ ≤ C5 * Real.sqrt (1 + Real.log d / Real.log ((T : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsq1 hC5.le
  have hlam_hi : lam ≤ C5 * Real.sqrt (1 + Real.log d) := by
    rw [hlam_def, lam1]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC5.le
    have : Real.log d / Real.log ((T : ℝ) + 1) ≤ Real.log d := div_le_self hlogd hL1
    linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hC5 hlam_lo
  have hgrad : ∀ i, |(∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ β k) * (D j).1 i) /
      n| ≤ lam / 4 := by
    intro i
    have hre := p4_reindex Sω (fun s => deriv (fun η => negLogDens g (R s ω k) η)
      (X s ω ⬝ᵥ β k) * X s ω i)
    simp only [hD]
    rw [hre, abs_div, abs_of_pos hnpos_r, div_le_iff₀ hnpos_r]
    have hτn : δG * nlow ≤ δG * n := mul_le_mul_of_nonneg_left hω hδG0
    have : δG * n ≤ lam / 4 * n := mul_le_mul_of_nonneg_right (by linarith) hnpos_r.le
    linarith [h1 i]
  have hdev : ∀ ξ' ∈ N, ∀ i l, |(∑ j, U.indicator (fun _ => (1 : ℝ)) (D j).1 *
      iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) /
        n - (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l| ≤ pstar * κ / (64 * s) := by
    intro ξ' hξ' i l
    set cc := (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l with hcc
    have hre := p4_reindex Sω (fun s => U.indicator (fun _ => (1 : ℝ)) (X s ω) *
      iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l)
    have hlt := h2 ξ' hξ' i l
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
    simp only [hD]
    rw [hre, div_sub' hnpos_r.ne', abs_div, abs_of_pos hnpos_r, div_le_iff₀ hnpos_r]
    have hτn : δH * nlow ≤ δH * n := mul_le_mul_of_nonneg_left hω hδH0
    have : δH * n ≤ pstar * κ / (64 * s) * n := mul_le_mul_of_nonneg_right hδH hnpos_r.le
    have hlt' : |∑ s ∈ Sω, U.indicator (fun _ => (1 : ℝ)) (X s ω) *
        iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
        (n : ℝ) * cc| < δH * nlow := by
      rw [hn_def]; exact hlt
    linarith
  have key := prop4_event_error 𝒳 PX ν g β xmax s Rmax βmin b h pstar κ σ σ2 σ3 Ko Ks hA1 hA3 hA4
    hA5 sel hsel k hk n hn1 D hD𝒳 hDr lam a hlam0 hca N hN hnet hgrad hdev
  have hbr : betaRandom sel t0 C5 a X R V A k T ω = twoStepEst sel lam a n D := by
    simp only [betaRandom, estOn]
    rw [if_neg hne]
  rw [hbr]
  refine key.trans ?_
  gcongr



end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

/-- **Proposition 4** (p. 18; proof: Lemma EC.9, p. ec18). Under A.1, A.3, A.4 and A.5, for every
`a > 2304 s/(p* κ)` there are constants `C₀ ≥ max{10, 16/p*}` and `C₅ > 0` such that, when the
G-MCP-Bandit runs with `t₀ = 2C₀|𝒦|` and `λ_{1,0} = C₅`, for every `T ≥ max{(t₀+1)²/e² − 1, e}` and
every `k ∈ 𝒦_o` the random-sample MCP estimator `β^random_k(T)` (2sWL with `λ₁(T)` on `ℛ_k(T)`)
satisfies `ℙ(‖β^random_k(T) − β_k‖₁ ≤ min{1/(σ₂x_max), h/(4eσ₂R_max x_max)}) ≥ 1 − 15/(T+1)`. -/
theorem solution {d K : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h pstar κ σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar)
    (hA4 : A4 𝒳 PX ν g β Ko h s b κ)
    (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    ∀ a : ℝ, 2304 * s / (pstar * κ) < a →
    ∃ C0 C5 : ℝ, 10 ≤ C0 ∧ 16 / pstar ≤ C0 ∧ 0 < C5 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel →
    ∀ T : ℕ, max ((2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1) (Real.exp 1) ≤ (T : ℝ) →
    ∀ k ∈ Ko,
      ENNReal.ofReal (1 - 15 / ((T : ℝ) + 1)) ≤
        P {ω | l1 (betaRandom sel (2 * C0 * K) C5 a X R V A k T ω - β k) ≤
          min (1 / (σ2 * xmax)) (h / (4 * Real.exp 1 * σ2 * Rmax * xmax))} := by
  classical
  intro a ha
  have hxmax : 0 < xmax := hA1.1
  have hs : 0 < s := hA1.2.1
  have hRmax : 0 < Rmax := hA1.2.2.1
  have hb : 0 < b := hA1.2.2.2.2.1
  have hh : 0 < h := hA3.1
  have hpstar : 0 < pstar := hA3.2.1
  have hκ : 0 < κ := hA4.1
  have hσ : 0 < σ := hA5.1
  have hσ2 : 0 < σ2 := hA5.2.1
  have hσ3 : 0 < σ3 := hA5.2.2.1
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hdr
  -- constants
  set εs := min (1 / (σ2 * xmax)) (h / (4 * Real.exp 1 * σ2 * Rmax * xmax)) with hεs_def
  have hεs : 0 < εs := lt_min (by positivity) (by positivity)
  set Lg := Real.sqrt (1 + Real.log d) with hLg_def
  have hLg : 1 ≤ Lg := by
    rw [hLg_def, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  set C5 := εs * (pstar * κ) / (20 * s * Lg) with hC5_def
  have hC5 : 0 < C5 := by positivity
  obtain ⟨N, hN, hnet⟩ := l1_ball_net (d := d) b (pstar * κ / (64 * s * σ3 * xmax ^ 3)) hb.le
    (by positivity)
  set δG := min (C5 / 4) (σ * xmax) with hδG
  set δH := min (pstar * κ / (64 * s)) (σ2 * xmax ^ 2) with hδH
  have hδG0 : 0 < δG := lt_min (by positivity) (by positivity)
  have hδH0 : 0 < δH := lt_min (by positivity) (by positivity)
  set C0 := max (max 20 (16 / pstar)) (max (max (2048 * (σ * xmax) ^ 2 / δG ^ 2)
    (2048 * (σ2 * xmax ^ 2) ^ 2 / δH ^ 2)) (2 * (N.card : ℝ) * (d : ℝ) ^ 2 + 2 * d)) with hC0_def
  have hC0_20 : 20 ≤ C0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC0_p : 16 / pstar ≤ C0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0_G : 2048 * (σ * xmax) ^ 2 / δG ^ 2 ≤ C0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC0_H : 2048 * (σ2 * xmax ^ 2) ^ 2 / δH ^ 2 ≤ C0 :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC0_N : 2 * (N.card : ℝ) * (d : ℝ) ^ 2 + 2 * d ≤ C0 :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 < C0 := by linarith
  have hca : 15 ≤ pstar * κ / (4 * s) * a := by
    have h1 := mul_lt_mul_of_pos_left ha (by positivity : 0 < pstar * κ / (4 * s))
    have h2 : pstar * κ / (4 * s) * (2304 * s / (pstar * κ)) = 576 := by field_simp; ring
    linarith
  have hfinal : 20 * s * (C5 * Lg) / (pstar * κ) = εs := by
    rw [hC5_def]; field_simp
  refine ⟨C0, C5, by linarith, hC0_p, hC5, ?_⟩
  intro Ω _ P _ X R V A hprim sel hsel T hT k hk
  haveI hPX : IsProbabilityMeasure PX := by
    rw [← hprim.law_X 1 le_rfl]
    exact Measure.isProbabilityMeasure_map (hprim.measurable_X 1 le_rfl).aemeasurable
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  have heT : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hL1 := p4_L T heT
  have hL0 : 0 < Real.log ((T : ℝ) + 1) := by linarith
  have hTC0 : C0 ≤ (T : ℝ) + 1 := p4_TC0 C0 K hK (by linarith) T ((le_max_left _ _).trans hT)
  have hm := p4_m C0 hC0 K hK T heT
  have hKpos : 0 < K := by omega
  have ht0 : 0 < 2 * C0 * K := by positivity
  have h2d : 2 * (d : ℝ) ≤ (T : ℝ) + 1 := by
    have : 0 ≤ 2 * (N.card : ℝ) * (d : ℝ) ^ 2 := by positivity
    linarith
  have h2N : 2 * (N.card : ℝ) * (d : ℝ) ^ 2 ≤ (T : ℝ) + 1 := by
    have : 0 ≤ 2 * (d : ℝ) := by positivity
    linarith
  have hEg := p4_grad_union P 𝒳 PX ν g β xmax s Rmax βmin b σ σ2 σ3 X R V A hglm hprim hA1 hA5 k
    (2 * C0 * K) ht0 T C0 δG hC0 hL0 hm hδG0 (min_le_right _ _) hC0_G h2d
  have hUm := p4_measurableSet_optRegion hglm hprim.measurableSet_domain β h k
  have hEh := p4_hess_union P 𝒳 PX ν g β xmax s Rmax βmin b h σ σ2 σ3 X R V A hglm hprim hA1 hA5 k
    hUm N hN (2 * C0 * K) ht0 T C0 δH hC0 hL0 hm hδH0 (min_le_right _ _) hC0_H h2N
  have hAP := random_sample_size_lower hK C0 hC0_20 P V A hprim.coins T hT k
  have hAP' := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp hAP
  set Aset := {ω | C0 * Real.log ((T : ℝ) + 1) / 4 ≤
    ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ)} with hAset
  set Gset := {ω | l1 (betaRandom sel (2 * C0 * K) C5 a X R V A k T ω - β k) ≤ εs} with hGset
  set Eg := ⋃ i : Fin d, {ω | δG * (C0 * Real.log ((T : ℝ) + 1) / 4) ≤
      |∑ s ∈ randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i|} with hEg_def
  set Eh := ⋃ ξ' ∈ N, ⋃ i : Fin d, ⋃ l : Fin d, {ω | δH * (C0 * Real.log ((T : ℝ) + 1) / 4) ≤
      |∑ s ∈ randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)|} with hEh_def
  have hsub : Aset ⊆ Gset ∪ Eg ∪ Eh := by
    intro ω hω
    by_cases h1 : ω ∈ Eg
    · exact Or.inl (Or.inr h1)
    by_cases h2 : ω ∈ Eh
    · exact Or.inr h2
    left; left
    simp only [hEg_def, hEh_def, Set.mem_iUnion, not_exists, Set.mem_setOf_eq, not_le] at h1 h2
    have := p4_good hd 𝒳 PX ν g β xmax s Rmax βmin b h pstar κ σ σ2 σ3 Ko Ks hA1 hA3 hA4 hA5
      X R V A hprim.mem_domain hprim.reward_bounded sel hsel k hk (2 * C0 * K) C5 a T hC5 hca N hN
      hnet (C0 * Real.log ((T : ℝ) + 1) / 4) δG δH (by positivity) hδG0.le (min_le_left _ _)
      hδH0.le (min_le_left _ _) hL1 ω hω h1 h2
    show l1 (betaRandom sel (2 * C0 * K) C5 a X R V A k T ω - β k) ≤ εs
    rw [← hfinal]; exact this
  have hcomb : P.real Aset ≤ P.real Gset + P.real Eg + P.real Eh := by
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have := measureReal_union_le (μ := P) Gset Eg
    linarith
  have hA2 : 1 - 2 / ((T : ℝ) + 1) ≤ P.real Aset := hAP'
  have hEg2 : P.real Eg ≤ 1 / ((T : ℝ) + 1) := hEg
  have hEh2 : P.real Eh ≤ 1 / ((T : ℝ) + 1) := hEh
  refine ENNReal.ofReal_le_of_le_toReal ?_
  show 1 - 15 / ((T : ℝ) + 1) ≤ P.real Gset
  have h11 : 0 ≤ 11 / ((T : ℝ) + 1) := by positivity
  have e : 1 - 2 / ((T : ℝ) + 1) - 1 / ((T : ℝ) + 1) - 1 / ((T : ℝ) + 1) =
    1 - 15 / ((T : ℝ) + 1) + 11 / ((T : ℝ) + 1) := by ring
  linarith

