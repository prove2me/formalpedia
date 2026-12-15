-- Prove2me | solution 1 for ParetoDDO.eq_E_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:16:13.600636+00:00
-- url     : https://prove2.me/submissions/9703b5d0-c6e6-41f8-b77b-8b486f17478a

import Mathlib
import Definitions.hex_5f.hex_27.Def_ParetoDDO_Setting
import Definitions.hex_16.hex_a4.Def_ParetoDDO_Statistic
import Definitions.hex_a3.hex_be.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ParetoDDO

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

/-- The moment generating function as a lower integral. -/
noncomputable def Lmgf {m0 : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → Vec d) (u : Vec d) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp ⟪u, Y ω⟫) ∂μ

lemma measurable_exp_inner {m : MeasurableSpace Ω} {Y : Ω → Vec d} (hY : Measurable[m] Y)
    (u : Vec d) : Measurable[m] (fun ω => Real.exp ⟪u, Y ω⟫) :=
  Real.measurable_exp.comp (measurable_const.inner hY)

lemma integrable_iff_Lmgf {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) :
    Integrable (fun ω => Real.exp ⟪u, Y ω⟫) μ ↔ Lmgf μ Y u ≠ ⊤ := by
  have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp ⟪u, Y ω⟫ := ae_of_all _ fun _ => (Real.exp_pos _).le
  constructor
  · intro h
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp h.2).ne
  · intro h
    exact ⟨(measurable_exp_inner hY u).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr h.lt_top⟩

lemma Lmgf_pos {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Vec d} (hY : Measurable Y) (u : Vec d) : 0 < Lmgf μ Y u := by
  unfold Lmgf
  rw [lintegral_pos_iff_support (measurable_exp_inner hY u).ennreal_ofReal]
  have : Function.support (fun ω => ENNReal.ofReal (Real.exp ⟪u, Y ω⟫)) = Set.univ := by
    ext ω; simp [Real.exp_pos]
  rw [this]; simp

lemma logMGF_eq {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) :
    logMGF μ Y u = if Lmgf μ Y u = ⊤ then ⊤ else ((Real.log (Lmgf μ Y u).toReal : ℝ) : EReal) := by
  unfold logMGF
  by_cases h : Integrable (fun ω => Real.exp ⟪u, Y ω⟫) μ
  · have h' := (integrable_iff_Lmgf hY u).mp h
    rw [if_pos h, if_neg h']
    have : ENNReal.ofReal (∫ ω, Real.exp ⟪u, Y ω⟫ ∂μ) = Lmgf μ Y u :=
      ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [← this, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  · have h' : Lmgf μ Y u = ⊤ := by
      by_contra hne; exact h ((integrable_iff_Lmgf hY u).mpr hne)
    rw [if_neg h, if_pos h']

lemma logMGF_ne_top_iff {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) : logMGF μ Y u ≠ ⊤ ↔ Lmgf μ Y u ≠ ⊤ := by
  rw [logMGF_eq hY u]
  by_cases h : Lmgf μ Y u = ⊤
  · simp [h]
  · simp [h]

lemma logMGF_toReal {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) (h : Lmgf μ Y u ≠ ⊤) :
    logMGF μ Y u = ((Real.log (Lmgf μ Y u).toReal : ℝ) : EReal) := by
  rw [logMGF_eq hY u, if_neg h]

/-- Change of measure for functions measurable with respect to a sub-σ-algebra. -/
lemma lintegral_change {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ ν : @Measure Ω m0}
    {w : Ω → ℝ≥0∞} (hw : Measurable[m] w)
    (h : ∀ A, MeasurableSet[m] A → μ A = ∫⁻ ω in A, w ω ∂ν) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ ω, f ω * w ω ∂ν := by
  have htrim : μ.trim hm = (ν.trim hm).withDensity w := by
    refine @Measure.ext Ω m _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq hm hA, withDensity_apply _ hA, restrict_trim hm _ hA,
      lintegral_trim hm hw, h A hA]
  rw [← lintegral_trim hm hf, htrim, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_trim hm (hw.mul hf)]
  simp [mul_comm]

/-- The exponential-family density: the moment generating functions of `P θ` and of the
baseline are related by a shift. -/
lemma Lmgf_shift {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (θ : Vec d) (hθ : θ ∈ Θ) (T : ℕ) (hT : 1 ≤ T) (u : Vec d) :
    Lmgf (P θ) (Ŝ T) u =
      ENNReal.ofReal (Real.exp (-(logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal)) *
        Lmgf (P θbar) (Ŝ T) (u + (T : ℝ) • g θ) := by
  have hYm := hadapt T hT
  have hm := histSigma_le hξ T
  set a := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal with ha
  have hw : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal
      (Real.exp (⟪(T : ℝ) • g θ, Ŝ T ω⟫ - a))) := by
    have h1 : Measurable[histSigma ξ T] (fun ω => ⟪(T : ℝ) • g θ, Ŝ T ω⟫ - a) :=
      (measurable_const.inner hYm).sub_const a
    exact (Real.measurable_exp.comp h1).ennreal_ofReal
  have hf : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal (Real.exp ⟪u, Ŝ T ω⟫)) :=
    (measurable_exp_inner hYm u).ennreal_ofReal
  unfold Lmgf
  rw [lintegral_change hm hw (h41.density θ hθ T hT) hf]
  rw [← lintegral_const_mul _ ((measurable_exp_inner (hYm.mono hm le_rfl) _).ennreal_ofReal)]
  congr 1
  ext ω
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, inner_add_left]
  congr 2
  ring

end ParetoDDO.Aux

open ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

lemma setLintegral_change {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ ν : @Measure Ω m0}
    {w : Ω → ℝ≥0∞} (hw : Measurable[m] w)
    (h : ∀ A, MeasurableSet[m] A → μ A = ∫⁻ ω in A, w ω ∂ν) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) (A : Set Ω) (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, f ω ∂μ = ∫⁻ ω in A, f ω * w ω ∂ν := by
  rw [← lintegral_indicator (hm A hA), ← lintegral_indicator (hm A hA),
    lintegral_change hm hw h (hf.indicator hA)]
  congr 1
  ext ω
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Equation (E.3): finiteness, value of the normalizing constant, and the density. -/
lemma E3 {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (θ θ' : Vec d) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (T : ℕ) (hT : 1 ≤ T) :
    logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ')) ≠ ⊤ ∧
      (∀ A : Set Ω, MeasurableSet[histSigma ξ T] A →
        P θ A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal)) ∂(P θ')) ∧
      (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal =
      (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal -
        (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal := by
  have hYm := hadapt T hT
  have hm := histSigma_le hξ T
  have hY : Measurable (Ŝ T) := hYm.mono hm le_rfl
  haveI := hprob θbar h41.base_mem
  have hLθ : Lmgf (P θbar) (Ŝ T) ((T : ℝ) • g θ) ≠ ⊤ :=
    (logMGF_ne_top_iff hY _).mp (h41.mem_dom θ hθ T hT)
  have hshift := Lmgf_shift ξ hξ P Θ Ŝ hadapt θbar g h41 θ' hθ' T hT ((T : ℝ) • (g θ - g θ'))
  have hsum : (T : ℝ) • (g θ - g θ') + (T : ℝ) • g θ' = (T : ℝ) • g θ := by
    rw [smul_sub]; abel
  rw [hsum] at hshift
  have hfin : Lmgf (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ')) ≠ ⊤ := by
    rw [hshift]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLθ
  have hval : (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal =
      (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal -
        (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal := by
    rw [logMGF_toReal hY _ hfin, logMGF_toReal hY _ hLθ, EReal.toReal_coe, EReal.toReal_coe,
      hshift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne'
        (ENNReal.toReal_pos (Lmgf_pos hY _).ne' hLθ).ne', Real.log_exp]
    ring
  refine ⟨(logMGF_ne_top_iff hY _).mpr hfin, ?_, hval⟩
  intro A hA
  rw [hval]
  set a := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal
  set a' := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal
  have hw : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal
      (Real.exp (⟪(T : ℝ) • g θ', Ŝ T ω⟫ - a'))) :=
    (Real.measurable_exp.comp ((measurable_const.inner hYm).sub_const a')).ennreal_ofReal
  have hf : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal
      (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ - (a - a')))) :=
    (Real.measurable_exp.comp
      ((measurable_const.inner (hYm.const_smul (T : ℝ))).sub_const _)).ennreal_ofReal
  rw [setLintegral_change hm hw (h41.density θ' hθ' T hT) hf A hA, h41.density θ hθ T hT A hA]
  congr 1
  ext ω
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left]
  ring

lemma logMGF_coe_toReal {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d} {u : Vec d}
    (h : logMGF μ Y u ≠ ⊤) : logMGF μ Y u = (((logMGF μ Y u).toReal : ℝ) : EReal) := by
  unfold logMGF at h ⊢
  split_ifs with hi
  · simp
  · simp [hi] at h

end ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

/-- `Λ(η, θ')` is finite at the tilt `η = g θ₀ - g θ'`, and it is the limit of the normalized
log-moment generating functions as real numbers. -/
lemma tilt_finite {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ₀ θ' : Vec d) (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) :
    ∃ ℓ : ℝ, Λ (g θ₀ - g θ') θ' = (ℓ : EReal) ∧
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ *
        (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ'))).toReal) atTop (𝓝 ℓ) := by
  have h1 := h42.tendsto θ' hθ' (g θ₀ - g θ')
  have h2 := h42.tendsto θ₀ hθ₀ (g θ' - g θ₀)
  have hf : ∀ T : ℕ, 1 ≤ T → (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ')) = (((T : ℝ)⁻¹ *
        (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ'))).toReal : ℝ) : EReal) := by
    intro T hT
    have h := (E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ₀ θ' hθ₀ hθ' T hT).1
    rw [EReal.coe_mul, ← logMGF_coe_toReal h]
  have hg : ∀ T : ℕ, 1 ≤ T → (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ₀) (Ŝ T) ((T : ℝ) • (g θ' - g θ₀)) = -((((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ'))) := by
    intro T hT
    have ha := E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ₀ θ' hθ₀ hθ' T hT
    have hb := E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ' θ₀ hθ' hθ₀ T hT
    rw [hf T hT, logMGF_coe_toReal hb.1, ← EReal.coe_mul, ← EReal.coe_neg, hb.2.2, ha.2.2]
    congr 1
    ring
  have h3 : Tendsto (fun T : ℕ => -((((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ')))) atTop (𝓝 (Λ (g θ' - g θ₀) θ₀)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT using hg T hT
  have h4 : Tendsto (fun T : ℕ => -((((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ')))) atTop (𝓝 (-Λ (g θ₀ - g θ') θ')) :=
    (continuous_neg.tendsto _).comp h1
  have heq := tendsto_nhds_unique h3 h4
  have hnt : Λ (g θ₀ - g θ') θ' ≠ ⊤ := by
    intro htop
    rw [htop, EReal.neg_top] at heq
    exact h42.ne_bot θ₀ hθ₀ _ heq
  have hnb := h42.ne_bot θ' hθ' (g θ₀ - g θ')
  refine ⟨(Λ (g θ₀ - g θ') θ').toReal, (EReal.coe_toReal hnt hnb).symm, ?_⟩
  rw [← EReal.tendsto_coe, EReal.coe_toReal hnt hnb]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT using hf T hT

end ParetoDDO.Aux

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ₀ θ' : Vec d) (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) (s₀ : Vec d) (δ : ℝ) (hδ : 0 < δ)
    (E : ℕ → Set Ω) (hE : ∀ T, 1 ≤ T → MeasurableSet[histSigma ξ T] (E T))
    (hEsub : ∀ T, 1 ≤ T → E T ⊆ {ω | ‖Ŝ T ω - s₀‖ ≤ δ}) :
    Λ (g θ₀ - g θ') θ' - ((⟪g θ₀ - g θ', s₀⟫ + ‖g θ₀ - g θ'‖ * δ : ℝ) : EReal) +
        decayRate (P θ₀) E ≤ decayRate (P θ') E := by
  obtain ⟨ℓ, hℓ, hlim⟩ := tilt_finite ξ hξ P Θ hP.isProbabilityMeasure Ŝ hS.adapted θbar g h41
    Λ h42 θ₀ θ' hθ₀ hθ'
  set η := g θ₀ - g θ' with hη
  set κ : ℝ := ⟪η, s₀⟫ + ‖η‖ * δ with hκ
  set b : ℕ → ℝ := fun T => (logMGF (P θ') (Ŝ T) ((T : ℝ) • η)).toReal with hb
  set v : ℕ → EReal := fun T => (((T : ℝ)⁻¹ * b T - κ : ℝ) : EReal) with hv
  set u : ℕ → EReal := fun T => (((T : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P θ₀ (E T)) with hu
  have hvlim : Tendsto v atTop (𝓝 (((ℓ - κ : ℝ)) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hlim.sub_const κ)
  have hpt : ∀ᶠ T in atTop, (u + v) T ≤
      (((T : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P θ' (E T)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hm := histSigma_le hξ T
    have hden := (E3 ξ hξ P Θ hP.isProbabilityMeasure Ŝ hS.adapted θbar g h41 θ₀ θ' hθ₀ hθ' T
      hT).2.1 (E T) (hE T hT)
    have hbound : P θ₀ (E T) ≤ ENNReal.ofReal (Real.exp ((T : ℝ) * κ - b T)) * P θ' (E T) := by
      rw [hden, ← setLIntegral_const]
      refine setLIntegral_mono' (hm _ (hE T hT)) (fun ω hω => ?_)
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h1 : ‖Ŝ T ω - s₀‖ ≤ δ := hEsub T hT hω
      have h2 : ⟪η, Ŝ T ω - s₀⟫ ≤ ‖η‖ * δ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      have h3 : ⟪η, (T : ℝ) • Ŝ T ω⟫ = (T : ℝ) * (⟪η, s₀⟫ + ⟪η, Ŝ T ω - s₀⟫) := by
        rw [real_inner_smul_right, inner_sub_right]; ring
      have h4 : (T : ℝ) * (⟪η, s₀⟫ + ⟪η, Ŝ T ω - s₀⟫) ≤ (T : ℝ) * κ :=
        mul_le_mul_of_nonneg_left (by rw [hκ]; linarith) hTpos.le
      show ⟪η, (T : ℝ) • Ŝ T ω⟫ - b T ≤ (T : ℝ) * κ - b T
      linarith
    have hlog : ENNReal.log (P θ₀ (E T)) ≤
        (((T : ℝ) * κ - b T : ℝ) : EReal) + ENNReal.log (P θ' (E T)) := by
      have := ENNReal.log_le_log hbound
      rwa [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at this
    have hinv : (0 : EReal) ≤ (((T : ℝ)⁻¹ : ℝ) : EReal) := by
      exact_mod_cast inv_nonneg.mpr hTpos.le
    have hmul := mul_le_mul_of_nonneg_left hlog hinv
    rw [EReal.left_distrib_of_nonneg_of_ne_top hinv (EReal.coe_ne_top _), ← EReal.coe_mul] at hmul
    have hc : (T : ℝ)⁻¹ * ((T : ℝ) * κ - b T) = -((T : ℝ)⁻¹ * b T - κ) := by
      field_simp; ring
    rw [hc] at hmul
    have := EReal.sub_le_of_le_add' hmul
    show u T + v T ≤ _
    rw [hv, hu]
    simp only
    rwa [EReal.coe_neg, sub_eq_add_neg, neg_neg] at this
  have h1 : limsup u atTop + liminf v atTop ≤ limsup (u + v) atTop := EReal.le_limsup_add
  have h2 : limsup (u + v) atTop ≤ decayRate (P θ') E := limsup_le_limsup hpt
  rw [hvlim.liminf_eq] at h1
  rw [hℓ, ← EReal.coe_sub, add_comm]
  exact h1.trans h2
