-- Prove2me | solution 1 for KLP2012.Bridges.sourceCellBandBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:33:48.204221+00:00
-- url     : https://prove2.me/submissions/e5f4d614-c741-4d5a-9c03-ca22090776d7

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b6.hex_2e.Thm_Noba2018_Periodic_expected_discounted_source_cell
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s≤t) (q ε : ℝ) (hq : 0≤q) (hε : 0≤ε)
    (Z : Ω → ℝ) (hZ : Measurable[𝓕 s] Z)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (f G : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x,‖f x‖≤M)
    (hG : IntegrableOn (fun ω=>G (Z ω)) A P)
    (hSmall : ∀ ω∈A,
      |Real.exp (-q*(↑(t-s):ℝ))*(∫ η,f (Z ω+X.X (t-s) η) ∂P)
        -f (Z ω)-(↑(t-s):ℝ)*G (Z ω)| ≤ (↑(t-s):ℝ)*ε) :
    (∫ ω in A, Real.exp (-q*(t:ℝ))*f (Z ω+(X.X t ω-X.X s ω)) -
      Real.exp (-q*(s:ℝ))*f (Z ω) ∂P) ≤
      (∫ ω in A, Real.exp (-q*(s:ℝ))*(↑(t-s):ℝ)*G (Z ω) ∂P)+(↑(t-s):ℝ)*ε := by
  haveI := X.isProbability
  let d : ℝ := ↑(t-s)
  let E (y : ℝ≥0) := Real.exp (-q*(y:ℝ))
  let F (ω : Ω) := E t*(∫ ξ,f (Z ω+X.X (t-s) ξ) ∂P)-E s*f (Z ω)
  let B (ω : Ω) := E s*d*G (Z ω)
  have hAm : MeasurableSet A := 𝓕.le s A hA
  classical
  have e := Noba2018.Periodic.expected_discounted_source_cell X s t hst q Z hZ A hA f hf M hM
  change (∫ ω in A,E t*f (Z ω+(X.X t ω-X.X s ω))-E s*f (Z ω) ∂P)≤_
  have heq : (∫ ω in A,E t*f (Z ω+(X.X t ω-X.X s ω))-E s*f (Z ω) ∂P) =
      ∫ ω in A,F ω ∂P := by
    rw [←integral_indicator hAm,←integral_indicator hAm]
    exact e
  rw [heq]
  have hDm : 0≤d := (t-s).2
  have hep : E t=E s*Real.exp (-q*d) := by
    unfold E d
    rw [←Real.exp_add,NNReal.coe_sub hst]
    congr 1; ring
  have hE1 : E s≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) s.2)
  have hPoint (ω : Ω) (hω : ω∈A) : F ω≤B ω+d*ε := by
    have h := (le_abs_self _).trans (hSmall ω hω)
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-q*(s:ℝ)))
    have hh' := mul_le_mul_of_nonneg_right hE1 (mul_nonneg hDm hε)
    dsimp only [F,B]
    rw [hep]
    nlinarith only [hh,hh']
  have hF : IntegrableOn F A P := by
    have mZ : Measurable Z := hZ.mono (𝓕.le s) le_rfl
    have mX : Measurable (X.X (t-s)) := (X.adapted (t-s)).mono (𝓕.le (t-s)) le_rfl
    have mT : StronglyMeasurable (fun p : Ω×Ω=>f (Z p.1+X.X (t-s) p.2)) :=
      (hf.comp ((mZ.comp measurable_fst).add (mX.comp measurable_snd))).stronglyMeasurable
    have hFm : Measurable F := ((mT.integral_prod_right' (ν:=P)).measurable.const_mul _).sub
      ((hf.comp mZ).const_mul _)
    have hNorm (ω : Ω) : ‖F ω‖≤‖E t‖*M+‖E s‖*M := by
      have hInt : ‖∫ ξ,f (Z ω+X.X (t-s) ξ) ∂P‖≤M := by
        simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
          (norm_integral_le_of_norm_le_const (μ:=P) (f:=fun ξ=>f (Z ω+X.X (t-s) ξ))
            (ae_of_all P (fun ξ=>hM _)))
      dsimp only [F]
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hInt (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)))
    exact ((integrable_const _).mono' hFm.aestronglyMeasurable (ae_of_all P hNorm)).restrict
  have hBi : IntegrableOn B A P := hG.const_mul _
  have hCon : IntegrableOn (fun _ : Ω=>d*ε) A P := (integrable_const _).restrict
  have hcompare := integral_mono_ae hF (hBi.add hCon)
    ((ae_restrict_iff' hAm).2 (Eventually.of_forall hPoint))
  change (∫ ω in A,F ω ∂P) ≤ ∫ ω in A,B ω+d*ε ∂P at hcompare
  rw [integral_add hBi hCon,setIntegral_const,smul_eq_mul] at hcompare
  change (∫ ω in A,F ω ∂P)≤(∫ ω in A,B ω ∂P)+P.real A*(d*ε) at hcompare
  have hmeasure : P.real A≤1 := by simpa [Measure.real] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (prob_le_one (μ:=P) (s:=A))
  have hm := mul_le_mul_of_nonneg_right hmeasure (mul_nonneg hDm hε)
  change (∫ ω in A,F ω ∂P)≤(∫ ω in A,B ω ∂P)+d*ε
  linarith only [hcompare,hm]
