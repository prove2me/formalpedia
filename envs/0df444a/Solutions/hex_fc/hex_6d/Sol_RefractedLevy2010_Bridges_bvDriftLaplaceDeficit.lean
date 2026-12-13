-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvDriftLaplaceDeficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:33.991092+00:00
-- url     : https://prove2.me/submissions/9bac4428-717f-4ec2-b58e-17b9d9bdfd26

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Theorems.hex_35.hex_95.Thm_RefractedLevy2010_Bridges_bvDriftLossMonotone

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    let S : ℝ → Ω → ℝ := fun t ω => (t.toNNReal : ℝ)*X.drift - X.X t.toNNReal ω
    ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        (1 - Real.exp (-((n : ℝ)+1) * (S (t+1/((n : ℝ)+1)) ω-S t ω))) ∂P)
        atTop (𝓝 0) := by
  letI := X.isProbability
  let S : ℝ → Ω → ℝ := fun t ω => (t.toNNReal : ℝ)*X.drift - X.X t.toNNReal ω
  change ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        (1 - Real.exp (-((n : ℝ)+1) * (S (t+1/((n : ℝ)+1)) ω-S t ω))) ∂P)
        atTop (𝓝 0)
  intro t ht
  let θ : ℕ → ℝ := fun n => (n : ℝ)+1
  have hθ (n : ℕ) : 0 < θ n := by dsimp [θ]; positivity
  let A : ℕ → ℝ := fun n => (X.ψ (θ n) - X.drift*θ n)/θ n
  have hLA : Tendsto A atTop (𝓝 0) := by
    have hT : Tendsto θ atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := ((bv_exponent_gap_div_tendsto_zero X hBV).comp hT).neg
    have h' : Tendsto (fun n => -( (X.drift*θ n-X.ψ (θ n))/θ n)) atTop (𝓝 0) :=
      by simpa only [Function.comp_def,neg_zero] using h
    refine h'.congr (fun n => ?_)
    dsimp [A]
    ring
  have hR : ∀ n, (∫⁻ ω, ENNReal.ofReal
      (1 - Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω))) ∂P) =
      ENNReal.ofReal (1-Real.exp (A n)) := by
    intro n
    let a := t.toNNReal
    let c := (t+1/(θ n)).toNNReal
    have hac : a ≤ c := Real.toNNReal_mono (le_add_of_nonneg_right (by positivity))
    have hlen : ((c-a : ℝ≥0) : ℝ) = 1/θ n := by
      rw [NNReal.coe_sub hac]
      change ((t+1/θ n).toNNReal : ℝ) - (t.toNNReal : ℝ) = _
      rw [Real.coe_toNNReal t ht.le, Real.coe_toNNReal _ (by positivity),add_sub_cancel_left]
    let k : ℝ → ℝ := fun z => Real.exp (θ n*z - X.drift)
    have hk : Measurable k := ((measurable_const.mul measurable_id).sub measurable_const).exp
    have hD := (X.stationaryIncrements a c hac).comp hk
    have hB := X.laplace (c-a) (θ n) (hθ n).le
    have hJ (ω : Ω) : k (X.X (c-a) ω) =
        Real.exp (-X.drift)*Real.exp (θ n*X.X (c-a) ω) := by
      dsimp [k]
      rw [show θ n * X.X (c-a) ω - X.drift = -X.drift + θ n * X.X (c-a) ω by ring,
        Real.exp_add]
    have hK : Integrable (fun ω => k (X.X (c-a) ω)) P := hB.1.const_mul _ |>.congr (Eventually.of_forall fun ω => (hJ ω).symm)
    have hE (ω : Ω) :
        Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω)) = k (X.X c ω-X.X a ω) := by
      dsimp [k,S]
      change Real.exp (-(θ n) * ((c : ℝ)*X.drift - X.X c ω - ((a : ℝ)*X.drift-X.X a ω))) = _
      congr 1
      have ha : (c : ℝ)-(a : ℝ) = 1/θ n := by rwa [NNReal.coe_sub hac] at hlen
      have hp : (θ n)*((c : ℝ)-(a : ℝ)) = 1 := by rw [ha]; field_simp [(hθ n).ne']
      calc
        _ = θ n*(X.X c ω-X.X a ω) - ((θ n)*((c : ℝ)-(a : ℝ)))*X.drift := by ring
        _ = _ := by rw [hp,one_mul]
    have hExp : Integrable (fun ω => Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω))) P :=
      (hD.integrable_iff.mpr hK).congr (Eventually.of_forall fun ω => (hE ω).symm)
    have hExpEq : (∫ ω, Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω)) ∂P) = Real.exp (A n) := by
      calc
        _ = ∫ ω, k (X.X c ω-X.X a ω) ∂P := integral_congr_ae (Eventually.of_forall hE)
        _ = ∫ ω, k (X.X (c-a) ω) ∂P := hD.integral_eq
        _ = Real.exp (A n) := by
          simp_rw [hJ]
          rw [integral_const_mul,hB.2,← Real.exp_add,hlen]
          congr 1
          dsimp [A,SpectrallyNegativeLevy.ψ]
          field_simp [(hθ n).ne']
          <;> ring
    have hnn : ∀ᵐ ω ∂P, 0 ≤ 1 - Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω)) := by
      filter_upwards [RefractedLevy2010.Bridges.bvDriftLossMonotone X hBV] with ω hw
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hθ n).le) (sub_nonneg.mpr (hw hac))))
    have hI : Integrable (fun ω => 1 - Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω))) P :=
      (integrable_const _).sub hExp
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
    change ENNReal.ofReal (∫ ω, (fun _ : Ω => (1 : ℝ)) ω -
      (fun ω => Real.exp (-(θ n) * (S (t+1/θ n) ω-S t ω))) ω ∂P) = _
    rw [integral_sub (integrable_const _) hExp,integral_const,hExpEq]
    simp
  change Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        (1 - Real.exp (-(θ n) * (S (t+1/(θ n)) ω-S t ω))) ∂P) atTop (𝓝 0)
  simp_rw [hR]
  simpa only [Function.comp_def,Real.exp_zero,sub_self,ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLA.rexp.const_sub 1)
