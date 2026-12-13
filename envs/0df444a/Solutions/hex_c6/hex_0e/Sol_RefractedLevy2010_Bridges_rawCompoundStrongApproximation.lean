-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rawCompoundStrongApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:36:01.895037+00:00
-- url     : https://prove2.me/submissions/c6fda9c0-f819-4882-9451-b2b9ba32e459

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_4f.hex_b1.Thm_AvramDividend_Classical_measure_eq_of_pos_mgf_on_ray
import Theorems.hex_c1.hex_b6.Thm_RefractedLevy2010_Bridges_gaussianNegativeCompoundCompactCoupling
import Theorems.hex_da.hex_d3.Thm_RefractedLevy2010_Bridges_jumpCutoffStrongApprox
import Theorems.hex_7d.hex_8f.Thm_RefractedLevy2010_Bridges_compactIndependentLevySumLimit
import Theorems.hex_63.hex_df.Thm_RefractedLevy2010_Bridges_levyMomentConvergenceFromExponents
import Theorems.hex_fa.hex_a4.Thm_RefractedLevy2010_Bridges_spectrallyNegativeNaturalDriver
import Theorems.hex_21.hex_a5.Thm_RefractedLevy2010_Bridges_negativeDiffusionAtomTriplet
import Theorems.hex_bf.hex_94.Thm_RefractedLevy2010_Bridges_compoundApproximationExponentLimit
import Theorems.hex_f1.hex_54.Thm_RefractedLevy2010_Bridges_bvApproximationRawDriftDiverges
import Theorems.hex_da.hex_c2.Thm_RefractedLevy2010_Bridges_levyLawFromMarginals

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : 0<δ) (hUBV : ¬ X.BoundedVariation) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (𝒢 : Filtration ℝ≥0 m') (𝒢n : ℕ → Filtration ℝ≥0 m')
      (Y : SpectrallyNegativeLevy Q 𝒢) (Yn : ∀ n,SpectrallyNegativeLevy Q (𝒢n n)),
      ¬ Y.BoundedVariation ∧ X.ψ=Y.ψ ∧
      IdentDistrib (fun ω t => X.X t ω) (fun ω t => Y.X t ω) P Q ∧ StrongApprox Y Yn δ := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let ν := X.ν
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  obtain ⟨Ω₁,m₁,P₁,K,J,hP₁,hJ⟩ := exists_isPoissonPointFamily ((volume : Measure ℝ).prod ν)
  letI := m₁
  letI := hP₁
  obtain ⟨ι,F,F₀,hι,hF,hmF,hmF₀,hF₀,hFa,hUF,hFm⟩ := Bridges.jumpCutoffStrongApprox P₁ ν hν K J hJ X.c
  obtain ⟨v,Ω₂,m₂,P₂,hP₂,hv,hσv,G,G₀,hG,hmG,hmG₀,hG₀,hGa,hUG,hGm⟩ :=
    Bridges.gaussianNegativeCompoundCompactCoupling X.σ X.σ_nonneg
  letI := m₂
  letI := hP₂
  let r (n : ℕ) := ((ι n:ℝ)+1)⁻¹
  let S (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {y : ℝ | r n ≤ |y|}
  let d (n : ℕ) := X.c-∫ z in S n,z ∂ν
  let ρ (n : ℕ) := ν.restrict (Iic (-r n))
  let η (n : ℕ) := ρ n + if X.σ=0 then 0 else ENNReal.ofReal ((v n:ℝ)^2) • Measure.dirac (-(X.σ/(v n:ℝ)))
  let Q := P₁.prod P₂
  let Z (n : ℕ) (t : ℝ≥0) (ω : Ω₁ × Ω₂) := F n t ω.1+G n t ω.2
  let Z₀ (t : ℝ≥0) (ω : Ω₁ × Ω₂) := F₀ t ω.1+G₀ t ω.2
  obtain ⟨hZ,hZ₀,hmZ,hmZ₀,hUZ,hNZ,hNZ₀⟩ :=
    Bridges.compactIndependentLevySumLimit P₁ P₂ F F₀ G G₀ hF hG hmF hmG hmF₀ hmG₀ hF₀ hG₀
      hUF hUG d (fun n => X.σ*(v n:ℝ)) hFa hGa
  have hR (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have hRmono : Antitone r := by
    intro n k h
    exact inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr (hι.monotone h)) 1)
  have hRlim : Tendsto r atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [r,Function.comp_def,one_div] using H.comp hι.tendsto_atTop
  have hvPos (n : ℕ) : 0 < v n := by exact_mod_cast X.σ_nonneg.trans_lt (hσv n)
  have hFin (n : ℕ) : ν (Iic (-r n))<⊤ := by
    apply lt_of_le_of_lt (measure_mono (show Iic (-r n) ⊆ {x : ℝ | r n ≤ |x|} from fun x hx => ?_))
      (hν.measure_setOf_abs_ge_lt_top (hR n))
    have h : x ≤ -r n := hx
    rw [mem_setOf_eq,abs_of_neg (h.trans_lt (neg_neg_of_pos (hR n)))]
    linarith
  haveI (n : ℕ) : IsFiniteMeasure (ρ n) := by
    refine ⟨?_⟩
    change (ν.restrict (Iic (-r n))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hFin n
  have hρ (n : ℕ) : ρ n (Ici 0)=0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self : ρ n ≤ ν) (Ici 0) |>.trans_eq X.ν_Ici)
  have hA (n : ℕ) := Bridges.negativeDiffusionAtomTriplet (ρ n) (hρ n) X.c X.σ (v n:ℝ)
    X.σ_nonneg (by exact_mod_cast hvPos n) (hσv n)
  have hM (n : ℕ) (t : ℝ≥0) (θ : ℝ) (hθ : 0≤θ) :
      Integrable (fun ω => Real.exp (θ*Z n t ω)) Q ∧
      (∫ ω,Real.exp (θ*Z n t ω) ∂Q)=Real.exp ((t:ℝ)*laplaceExponent X.c 0 (η n) θ) := by
    have h₁ := hFm n t θ hθ
    have h₂ := hGm n t θ
    have e (ω : Ω₁ × Ω₂) : Real.exp (θ*Z n t ω)=
        Real.exp (θ*F n t ω.1)*Real.exp (θ*G n t ω.2) := by
      rw [← Real.exp_add]; congr 1; dsimp [Z]; ring
    simp_rw [e]
    refine ⟨h₁.1.mul_prod h₂.1,?_⟩
    change (∫ ω : Ω₁ × Ω₂, Real.exp (θ*F n t ω.1)*Real.exp (θ*G n t ω.2) ∂(P₁.prod P₂))=_
    rw [integral_prod_mul (μ := P₁) (ν := P₂) (fun ω => Real.exp (θ*F n t ω)) (fun ω => Real.exp (θ*G n t ω)),h₁.2,h₂.2,← Real.exp_add,(hA n).2.2.2.2.2 θ hθ]
    congr 1
    ring
  have hp (θ : ℝ) (hθ : 0≤θ) : Tendsto (fun n => laplaceExponent X.c 0 (η n) θ) atTop (𝓝 (X.ψ θ)) := by
    have H := Bridges.compoundApproximationExponentLimit X r (fun n => (hR n).le) hRlim v hvPos hv.tendsto_atTop θ hθ
    exact H.congr fun n => ((hA n).2.2.2.2.2 θ hθ).symm
  have hM₀ := Bridges.levyMomentConvergenceFromExponents Q Z Z₀ hmZ hmZ₀ hUZ
    (fun n => laplaceExponent X.c 0 (η n)) X.ψ hp hM
  obtain ⟨𝒢,Y,hc,hσ,hνY,hYE⟩ := Bridges.spectrallyNegativeNaturalDriver Q Z₀ hZ₀ hmZ₀ hNZ₀
    X.c X.σ ν X.σ_nonneg X.ν_Ici X.ν_integrable hM₀
  choose 𝒢n Yn hcn hσn hνn hYnE using fun n =>
    Bridges.spectrallyNegativeNaturalDriver Q (Z n) (hZ n) (hmZ n) (hNZ.mono fun _ h => h n)
    X.c 0 (η n) le_rfl (hA n).2.1 (hA n).2.2.1 (hM n)
  have hYψ : X.ψ=Y.ψ := by unfold SpectrallyNegativeLevy.ψ; rw [hc,hσ,hνY]
  have hYUBV : ¬Y.BoundedVariation := by simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hνY] using hUBV
  have hYlaw : IdentDistrib (fun ω t=>X.X t ω) (fun ω t=>Y.X t ω) P Q := by
    have hXm (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
    have hYm (t : ℝ≥0) : Measurable (Y.X t) := (Y.adapted t).mono (𝒢.le t) le_rfl
    apply Bridges.levyLawFromMarginals P Q X.X Y.X
      (Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process P 𝓕 X)
      (Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q 𝒢 Y) hXm hYm
    intro t
    haveI : IsProbabilityMeasure (P.map (X.X t)) := Measure.isProbabilityMeasure_map (hXm t).aemeasurable
    haveI : IsProbabilityMeasure (Q.map (Y.X t)) := Measure.isProbabilityMeasure_map (hYm t).aemeasurable
    have H (θ : ℝ) : Measurable (fun z : ℝ => Real.exp (θ*z)) := (measurable_id.const_mul θ).exp
    apply measure_eq_of_pos_mgf_on_ray
      (fun θ hθ => (integrable_map_measure (H θ).aestronglyMeasurable (hXm t).aemeasurable).mpr (X.laplace t θ hθ.le).1)
      (fun θ hθ => (integrable_map_measure (H θ).aestronglyMeasurable (hYm t).aemeasurable).mpr (Y.laplace t θ hθ.le).1)
    intro θ hθ
    rw [integral_map (hXm t).aemeasurable (H θ).aestronglyMeasurable,
      integral_map (hYm t).aemeasurable (H θ).aestronglyMeasurable,
      (X.laplace t θ hθ.le).2,(Y.laplace t θ hθ.le).2]
    change Real.exp ((t:ℝ)*X.ψ θ)=Real.exp ((t:ℝ)*Y.ψ θ)
    rw [hYψ]
  have hDir (n : ℕ) : (Yn n).drift =
      X.c+(∫ z in Ioo (-1:ℝ) 0 ∩ Iic (-r n),-z ∂ν)+X.σ*(v n:ℝ) := by
    unfold SpectrallyNegativeLevy.drift
    rw [hcn,hνn,(hA n).2.2.2.2.1,show ρ n=ν.restrict (Iic (-r n)) from rfl,
      Measure.restrict_restrict measurableSet_Ioo,integral_neg]
    ring
  have hSFin (n : ℕ) : IntegrableOn (fun z : ℝ => -z) (Ioo (-1:ℝ) 0 ∩ Iic (-r n)) ν := by
    haveI : IsFiniteMeasure (ν.restrict (Ioo (-1:ℝ) 0 ∩ Iic (-r n))) := by
      refine ⟨?_⟩; rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt (hFin n)
    apply (integrable_const (1:ℝ)).mono' measurable_id.neg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter measurableSet_Iic) (μ := ν)] with z hz
    change ‖-z‖≤1
    rw [Real.norm_eq_abs,abs_neg,abs_of_neg hz.1.2]
    linarith [hz.1.1]
  have hD : Tendsto (fun n => (Yn n).drift) atTop atTop := by
    simp_rw [hDir]
    exact Bridges.bvApproximationRawDriftDiverges ν X.c X.σ X.σ_nonneg hUBV
      r hR hRmono hRlim hSFin v hv.tendsto_atTop
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_atTop.mp hD) (δ+1))
  let κ (n : ℕ) := j+n
  have hκ : StrictMono κ := fun _ _ h => Nat.add_lt_add_left h _
  refine ⟨Ω₁×Ω₂,inferInstance,Q,𝒢,fun n => 𝒢n (κ n),Y,fun n => Yn (κ n),hYUBV,hYψ,hYlaw,
    ?_,?_,fun _ => hD.comp hκ.tendsto_atTop⟩
  · intro n
    have hBV : (Yn (κ n)).BoundedVariation := ⟨hσn _,by rw [hνn]; exact (hA (κ n)).2.2.2.1⟩
    exact ⟨hBV,hδ,fun _ => by have hh := hj (κ n) (Nat.le_add_right _ _); linarith⟩
  · intro T
    filter_upwards [hUZ,hYE,ae_all_iff.mpr hYnE] with ω hU he hn e he'
    have H := hκ.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp (hU T)) e he')
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    refine ⟨N,fun n hn' t ht => ?_⟩
    rw [he t,hn (κ n) t,abs_sub_comm]
    simpa only [Real.dist_eq] using hN n hn' t (mem_Iic.mpr ht)
