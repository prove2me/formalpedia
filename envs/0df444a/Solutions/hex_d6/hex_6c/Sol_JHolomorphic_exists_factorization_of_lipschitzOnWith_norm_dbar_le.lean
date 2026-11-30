-- Prove2me | solution 1 for JHolomorphic.exists_factorization_of_lipschitzOnWith_norm_dbar_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:37:53.63656+00:00
-- url     : https://prove2.me/submissions/033f7a58-3654-477f-9639-a75a150bc30e

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_1a.hex_78.Thm_JHolomorphic_HasWeakPartialsOn_smul_left_of_lipschitzWith
import Theorems.hex_ca.hex_de.Thm_JHolomorphic_HasWeakPartialsOn_add
import Theorems.hex_e1.hex_c5.Thm_JHolomorphic_memLp_of_continuousOn_compact
import Theorems.hex_44.hex_57.Thm_JHolomorphic_exists_local_weak_solution
import Theorems.hex_c7.hex_97.Thm_JHolomorphic_differentiableOn_of_hasWeakPartialsOn
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open Metric MeasureTheory
open scoped NNReal

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped NNReal ENNReal

/-- Centred version. -/
theorem exists_factorization_of_lipschitzOnWith_zero (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (K : ℝ≥0) (hg : LipschitzOnWith K g (ball 0 ρ)) (M : ℝ)
    (hM : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) ρ)),
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    ∃ ε > (0 : ℝ), ε < ρ ∧ ∃ θ f : ℂ → ℂ, ContinuousOn θ (closedBall 0 ε) ∧
      (∀ z ∈ closedBall (0 : ℂ) ε, θ z ≠ 0) ∧ DifferentiableOn ℂ f (ball 0 ε) ∧
      ∀ z ∈ ball (0 : ℂ) ε, g z = θ z * f z := by
  -- global Lipschitz real and imaginary parts
  obtain ⟨β₁, hβ₁, hβ₁e⟩ := (Complex.reCLM.lipschitz.comp_lipschitzOnWith hg).extend_real
  obtain ⟨β₂, hβ₂, hβ₂e⟩ := (Complex.imCLM.lipschitz.comp_lipschitzOnWith hg).extend_real
  set G : ℂ → ℂ := fun z => (β₁ z : ℂ) + (β₂ z : ℂ) * Complex.I with hG_def
  have hgG : ∀ z ∈ ball (0 : ℂ) ρ, g z = G z := by
    intro z hz
    have h1 := hβ₁e hz
    have h2 := hβ₂e hz
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
    apply Complex.ext <;> simp [G, ← h1, ← h2]
  have hDgG : ∀ z ∈ ball (0 : ℂ) ρ, fderiv ℝ g z = fderiv ℝ G z := fun z hz =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hgG)
  have hGd : ∀ z, DifferentiableAt ℝ β₁ z → DifferentiableAt ℝ β₂ z → ∀ v,
      fderiv ℝ G z v = (fderiv ℝ β₁ z v : ℂ) + (fderiv ℝ β₂ z v : ℂ) * Complex.I := by
    intro z h1 h2 v
    have a1 : HasFDerivAt (fun x => (β₁ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ β₁ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z h1.hasFDerivAt
    have a2' : HasFDerivAt (fun x => (β₂ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ β₂ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z h2.hasFDerivAt
    have H : HasFDerivAt (fun x => (β₁ x : ℂ) + (β₂ x : ℂ) * Complex.I) _ z :=
      a1.add (HasFDerivAt.mul_const a2' Complex.I)
    rw [hG_def, H.fderiv]; simp; ring
  -- the coefficient
  set dbar : ℂ → ℂ := fun z => fderiv ℝ G z 1 + Complex.I * fderiv ℝ G z Complex.I
  set a : ℂ → ℂ := fun z => dbar z / G z
  set M' := max M 0
  have hGa : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) ρ)), G z * a z = dbar z ∧ ‖a z‖ ≤ M' := by
    filter_upwards [hM, ae_restrict_mem measurableSet_ball] with z hz hzb
    rw [hDgG z hzb, hgG z hzb] at hz
    by_cases h0 : G z = 0
    · have : dbar z = 0 := by
        have := hz; rw [h0, norm_zero, mul_zero] at this; exact norm_le_zero_iff.1 this
      simp [a, h0, this, M']
    · refine ⟨by simp [a]; field_simp, ?_⟩
      simp only [a, norm_div]
      rw [div_le_iff₀ (norm_pos_iff.2 h0)]
      exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let E1 := EuclideanSpace ℂ (Fin 1)
  let T : E1 →L[ℝ] E1 := (ContinuousLinearMap.id ℂ E1).restrictScalars ℝ
  let c : ℂ → ℂ := (ball (0 : ℂ) ρ).indicator a
  let A : ℂ → E1 →L[ℝ] E1 := fun z => c z • T
  have hAapp : ∀ z v, A z v = c z • v := fun z v => rfl
  have hcm : Measurable c := by
    refine Measurable.indicator ?_ measurableSet_ball
    have hG : Continuous G := by
      have := hβ₁.continuous; have := hβ₂.continuous
      fun_prop
    exact ((measurable_fderiv_apply_const ℝ G 1).add
      ((measurable_fderiv_apply_const ℝ G Complex.I).const_mul _)).div hG.measurable
  have hcb : ∀ᵐ z ∂volume, ‖c z‖ ≤ M' := by
    have h := (ae_restrict_iff' measurableSet_ball).1 hGa
    filter_upwards [h] with z hz
    by_cases hzb : z ∈ ball (0 : ℂ) ρ
    · simp only [c, indicator_of_mem hzb]; exact (hz hzb).2
    · simp [c, indicator_of_notMem hzb, M']
  have hAm : MemLp A (ENNReal.ofReal 3) (volume.restrict (ball 0 1)) := by
    haveI : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine MemLp.of_bound (hcm.aestronglyMeasurable.smul_const T) (M' * ‖T‖) ?_
    filter_upwards [ae_restrict_of_ae hcb] with z hz
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  -- Lemma 2.24
  have hev := exists_local_weak_solution 1 3 (by norm_num) A hAm (EuclideanSpace.single 0 1)
  have hρ2 : (0 : ℝ) < ρ / 2 := by linarith
  obtain ⟨ε₁, ⟨u, huc, hu0, us, ut, hW, hu, hus, hut, heq⟩, hε₁⟩ :=
    (hev.and (Ioo_mem_nhdsGT hρ2)).exists
  have hε₁0 : 0 < ε₁ := hε₁.1
  have hε₁ρ : ball (0 : ℂ) ε₁ ⊆ ball 0 ρ := ball_subset_ball (by linarith [hε₁.2])
  -- nonvanishing near `0`
  have hu00 : u 0 0 ≠ 0 := by rw [hu0]; simp
  have hnhds : (fun z => u z 0) ⁻¹' {0}ᶜ ∩ ball 0 ε₁ ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem ?_ (ball_mem_nhds _ hε₁0)
    have hc0 : ContinuousAt (fun z => u z 0) 0 :=
      ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℂ] ℂ).continuous.continuousAt).comp
        (huc.continuousAt (ball_mem_nhds _ hε₁0))
    exact hc0.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hu00)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
  set ε := min (δ / 2) (ε₁ / 2) with hε_def
  have hε : 0 < ε := by positivity
  have hεδ : closedBall (0 : ℂ) ε ⊆ ball 0 δ :=
    closedBall_subset_ball (by have := min_le_left (δ / 2) (ε₁ / 2); linarith)
  have hne : ∀ z ∈ closedBall (0 : ℂ) ε, u z 0 ≠ 0 := fun z hz => (hδsub (hεδ hz)).1
  have hsub1 : closedBall (0 : ℂ) ε ⊆ ball 0 ε₁ := fun z hz => (hδsub (hεδ hz)).2
  have hsubε : ball (0 : ℂ) ε ⊆ ball 0 ε₁ := ball_subset_closedBall.trans hsub1
  have hερ : ε < ρ := by
    have := min_le_right (δ / 2) (ε₁ / 2); linarith [hε₁.2]
  -- the product `G • u = β₁ • u + β₂ • (I • u)`
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hfin : ∀ K : Set ℂ, IsCompact K → IsFiniteMeasure (volume.restrict K) :=
    fun K hK => isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hMK : ∀ h : ℂ → E1, MemLp h (ENNReal.ofReal 3) (volume.restrict (ball 0 ε₁)) →
      ∀ K ⊆ ball (0 : ℂ) ε, MemLp h (ENNReal.ofReal 3) (volume.restrict K) :=
    fun h hh K hK => hh.mono_measure (Measure.restrict_mono (hK.trans hsubε) le_rfl)
  have hucε : ContinuousOn u (ball 0 ε) := huc.mono hsubε
  have hWε : HasWeakPartialsOn (ball 0 ε) u us ut :=
    fun φ h1 h2 h3 => hW φ h1 h2 (h3.trans hsubε)
  have hWI : HasWeakPartialsOn (ball 0 ε) (fun z => Complex.I • u z)
      (fun z => Complex.I • us z) (fun z => Complex.I • ut z) := by
    intro φ h1 h2 h3
    obtain ⟨e1, e2⟩ := hWε φ h1 h2 h3
    refine ⟨?_, ?_⟩
    · simp_rw [smul_comm _ Complex.I]
      rw [integral_smul, integral_smul, e1, smul_neg]
    · simp_rw [smul_comm _ Complex.I]
      rw [integral_smul, integral_smul, e2, smul_neg]
  -- `L^p` facts on compacts
  have hbd : ∀ (β : ℂ → ℝ) (Kβ : ℝ≥0), LipschitzWith Kβ β → ∀ (v : ℂ) (K : Set ℂ),
      MemLp (fun z => fderiv ℝ β z v) ∞ (volume.restrict K) := by
    intro β Kβ hβ v K
    refine memLp_top_of_bound (measurable_fderiv_apply_const ℝ β v).aestronglyMeasurable
      (Kβ * ‖v‖) (Eventually.of_forall fun z => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hβ) (norm_nonneg _))
  have hcK : ∀ (β : ℂ → ℝ) (Kβ : ℝ≥0), LipschitzWith Kβ β → ∀ K : Set ℂ, IsCompact K →
      MemLp β ∞ (volume.restrict K) := fun β Kβ hβ K hK =>
    memLp_of_continuousOn_compact hK hβ.continuous.continuousOn
  have hIK : ∀ h : ℂ → E1, ∀ K : Set ℂ, MemLp h (ENNReal.ofReal 3) (volume.restrict K) →
      MemLp (fun z => Complex.I • h z) (ENNReal.ofReal 3) (volume.restrict K) :=
    fun h K hh => hh.const_smul Complex.I
  have huK : ∀ K ⊆ ball (0 : ℂ) ε, IsCompact K →
      MemLp u (ENNReal.ofReal 3) (volume.restrict K) := fun K hK hKc =>
    memLp_of_continuousOn_compact hKc (hucε.mono hK)
  -- pieces
  have hint0 : ∀ K ⊆ ball (0 : ℂ) ε, IsCompact K →
      IntegrableOn u K ∧ IntegrableOn us K ∧ IntegrableOn ut K := by
    intro K hK hKc; haveI := hfin K hKc
    exact ⟨(huK K hK hKc).integrable hp1, (hMK _ hus K hK).integrable hp1,
      (hMK _ hut K hK).integrable hp1⟩
  have hintI : ∀ K ⊆ ball (0 : ℂ) ε, IsCompact K →
      IntegrableOn (fun z => Complex.I • u z) K ∧ IntegrableOn (fun z => Complex.I • us z) K ∧
        IntegrableOn (fun z => Complex.I • ut z) K := by
    intro K hK hKc; obtain ⟨h1, h2, h3⟩ := hint0 K hK hKc
    exact ⟨h1.smul Complex.I, h2.smul Complex.I, h3.smul Complex.I⟩
  have hP1 := HasWeakPartialsOn.smul_left_of_lipschitzWith isOpen_ball hβ₁ hWε hint0
  have hP2 := HasWeakPartialsOn.smul_left_of_lipschitzWith isOpen_ball hβ₂ hWI hintI
  -- `L^p` of the two products and their partials
  have hmem : ∀ (β : ℂ → ℝ) (Kβ : ℝ≥0), LipschitzWith Kβ β → ∀ (w ws wt : ℂ → E1),
      ContinuousOn w (ball 0 ε) →
      (∀ K ⊆ ball (0 : ℂ) ε, IsCompact K → MemLp ws (ENNReal.ofReal 3) (volume.restrict K) ∧
        MemLp wt (ENNReal.ofReal 3) (volume.restrict K)) →
      ∀ K ⊆ ball (0 : ℂ) ε, IsCompact K →
        MemLp (fun z => β z • w z) (ENNReal.ofReal 3) (volume.restrict K) ∧
        MemLp (fun z => fderiv ℝ β z 1 • w z + β z • ws z) (ENNReal.ofReal 3)
          (volume.restrict K) ∧
        MemLp (fun z => fderiv ℝ β z Complex.I • w z + β z • wt z) (ENNReal.ofReal 3)
          (volume.restrict K) := by
    intro β Kβ hβ w ws wt hwc hwst K hK hKc
    have hwK : MemLp w (ENNReal.ofReal 3) (volume.restrict K) :=
      memLp_of_continuousOn_compact hKc (hwc.mono hK)
    obtain ⟨hs, ht⟩ := hwst K hK hKc
    refine ⟨hwK.smul (hcK β Kβ hβ K hKc), ?_, ?_⟩
    · exact (hwK.smul (hbd β Kβ hβ 1 K)).add (hs.smul (hcK β Kβ hβ K hKc))
    · exact (hwK.smul (hbd β Kβ hβ Complex.I K)).add (ht.smul (hcK β Kβ hβ K hKc))
  have hst0 : ∀ K ⊆ ball (0 : ℂ) ε, IsCompact K →
      MemLp us (ENNReal.ofReal 3) (volume.restrict K) ∧
        MemLp ut (ENNReal.ofReal 3) (volume.restrict K) :=
    fun K hK _ => ⟨hMK _ hus K hK, hMK _ hut K hK⟩
  have hstI : ∀ K ⊆ ball (0 : ℂ) ε, IsCompact K →
      MemLp (fun z => Complex.I • us z) (ENNReal.ofReal 3) (volume.restrict K) ∧
        MemLp (fun z => Complex.I • ut z) (ENNReal.ofReal 3) (volume.restrict K) :=
    fun K hK _ => ⟨hIK _ K (hMK _ hus K hK), hIK _ K (hMK _ hut K hK)⟩
  have hucI : ContinuousOn (fun z => Complex.I • u z) (ball 0 ε) :=
    fun z hz => (hucε z hz).const_smul Complex.I
  have hm1 := hmem β₁ _ hβ₁ u us ut hucε hst0
  have hm2 := hmem β₂ _ hβ₂ _ _ _ hucI hstI
  have hP := hP1.add hP2
    (fun K hK hKc => by
      haveI := hfin K hKc; obtain ⟨h1, h2, h3⟩ := hm1 K hK hKc
      exact ⟨h1.integrable hp1, h2.integrable hp1, h3.integrable hp1⟩)
    (fun K hK hKc => by
      haveI := hfin K hKc; obtain ⟨h1, h2, h3⟩ := hm2 K hK hKc
      exact ⟨h1.integrable hp1, h2.integrable hp1, h3.integrable hp1⟩)
  set P : ℂ → E1 := fun z => β₁ z • u z + β₂ z • (Complex.I • u z) with hP_def
  have hPc : ContinuousOn P (ball 0 ε) :=
    (hβ₁.continuous.continuousOn.smul hucε).add (hβ₂.continuous.continuousOn.smul hucI)
  have hPd : DifferentiableOn ℂ P (ball 0 ε) := by
    refine differentiableOn_of_hasWeakPartialsOn 1 3 (by norm_num) isOpen_ball P _ _ hPc hP
      (fun K hK hKc => ⟨memLp_of_continuousOn_compact hKc (hPc.mono hK),
        (hm1 K hK hKc).2.1.add (hm2 K hK hKc).2.1,
        (hm1 K hK hKc).2.2.add (hm2 K hK hKc).2.2⟩) ?_
    have hGa' : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) ε)), G z * a z = dbar z ∧ ‖a z‖ ≤ M' :=
      ae_restrict_of_ae_restrict_of_subset (hsubε.trans hε₁ρ) hGa
    have hdiff : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) ε)),
        DifferentiableAt ℝ β₁ z ∧ DifferentiableAt ℝ β₂ z :=
      ae_restrict_of_ae ((LipschitzWith.ae_differentiableAt (μ := volume) hβ₁).and
        (LipschitzWith.ae_differentiableAt (μ := volume) hβ₂))
    filter_upwards [hGa', hdiff, ae_restrict_of_ae_restrict_of_subset hsubε heq,
      ae_restrict_mem measurableSet_ball] with z hz hd hzeq hzb
    have hzρ : z ∈ ball (0 : ℂ) ρ := hε₁ρ (hsubε hzb)
    have hcz : c z = a z := by simp [c, indicator_of_mem hzρ]
    rw [hAapp, hcz] at hzeq
    generalize a z = az at hz hzeq
    have hD1 := hGd z hd.1 hd.2 1
    have hDI := hGd z hd.1 hd.2 Complex.I
    have hga := hz.1
    simp only [dbar, hD1, hDI, G] at hga
    ext i
    have hzi := congrArg (fun v : E1 => v i) hzeq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add, WithLp.ofLp_zero, Pi.smul_apply, Pi.add_apply, Pi.zero_apply] at hzi
    rw [show (az • u z).ofLp i = az * (u z).ofLp i from rfl] at hzi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Complex.real_smul]
    linear_combination (-(u z i)) * hga + (↑(β₁ z) + ↑(β₂ z) * Complex.I) * hzi
  -- conclusion
  refine ⟨ε, hε, hερ, fun z => (u z 0)⁻¹, fun z => P z 0, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.inv₀ ?_ hne
    exact (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℂ] ℂ).continuous.comp_continuousOn
      (huc.mono hsub1)
  · intro z hz; exact inv_ne_zero (hne z hz)
  · exact (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℂ] ℂ).differentiable.comp_differentiableOn hPd
  · intro z hz
    have hzρ : z ∈ ball (0 : ℂ) ρ := hε₁ρ (hsubε hz)
    have h0 := hne z (ball_subset_closedBall hz)
    rw [hgG z hzρ]
    simp only [P, G, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    field_simp

theorem exists_factorization_of_lipschitzOnWith_norm_dbar_le_aux (g : ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (K : ℝ≥0) (hg : LipschitzOnWith K g (ball z₀ ρ)) (M : ℝ)
    (hM : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ)),
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    ∃ ε > (0 : ℝ), ε < ρ ∧ ∃ θ f : ℂ → ℂ, ContinuousOn θ (closedBall z₀ ε) ∧
      (∀ z ∈ closedBall z₀ ε, θ z ≠ 0) ∧ DifferentiableOn ℂ f (ball z₀ ε) ∧
      ∀ z ∈ ball z₀ ε, g z = θ z * f z := by
  have hmem : ∀ w : ℂ, ∀ r : ℝ, w + z₀ ∈ ball z₀ r ↔ w ∈ ball (0 : ℂ) r := by
    intro w r; simp [mem_ball, dist_eq_norm]
  have hmemc : ∀ w : ℂ, ∀ r : ℝ, w + z₀ ∈ closedBall z₀ r ↔ w ∈ closedBall (0 : ℂ) r := by
    intro w r; simp [mem_closedBall, dist_eq_norm]
  have hg' : LipschitzOnWith K (fun w => g (w + z₀)) (ball 0 ρ) := by
    intro x hx y hy
    have := hg ((hmem x ρ).2 hx) ((hmem y ρ).2 hy)
    simpa [edist_dist, dist_eq_norm] using this
  have hM' : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) ρ)),
      ‖fderiv ℝ (fun w => g (w + z₀)) w 1 + Complex.I * fderiv ℝ (fun w => g (w + z₀)) w Complex.I‖
        ≤ M * ‖g (w + z₀)‖ := by
    have h1 := (ae_restrict_iff' measurableSet_ball).1 hM
    have h2 := (measurePreserving_add_right volume z₀).quasiMeasurePreserving.ae h1
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [h2] with w hw hwb
    rw [fderiv_comp_add_right]
    exact hw ((hmem w ρ).2 hwb)
  obtain ⟨ε, hε, hερ, θ, f, hθc, hθ0, hfd, hgf⟩ :=
    exists_factorization_of_lipschitzOnWith_zero _ ρ hρ K hg' M hM'
  refine ⟨ε, hε, hερ, fun z => θ (z - z₀), fun z => f (z - z₀), ?_, ?_, ?_, ?_⟩
  · refine hθc.comp (continuous_sub_right z₀).continuousOn fun z hz => ?_
    rw [← hmemc]; simpa using hz
  · intro z hz; exact hθ0 _ (by rw [← hmemc]; simpa using hz)
  · refine hfd.comp ((differentiable_id.sub_const z₀).differentiableOn) fun z hz => ?_
    rw [← hmem]; simpa using hz
  · intro z hz
    have := hgf (z - z₀) (by rw [← hmem]; simpa using hz)
    simpa using this

end JHolomorphic

open JHolomorphic

theorem solution (g : ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (K : ℝ≥0) (hg : LipschitzOnWith K g (ball z₀ ρ)) (M : ℝ)
    (hM : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ)),
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    ∃ ε > (0 : ℝ), ε < ρ ∧ ∃ θ f : ℂ → ℂ, ContinuousOn θ (closedBall z₀ ε) ∧
      (∀ z ∈ closedBall z₀ ε, θ z ≠ 0) ∧ DifferentiableOn ℂ f (ball z₀ ε) ∧
      ∀ z ∈ ball z₀ ε, g z = θ z * f z :=
  JHolomorphic.exists_factorization_of_lipschitzOnWith_norm_dbar_le_aux g z₀ ρ hρ K hg M hM
