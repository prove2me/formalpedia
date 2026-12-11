-- Prove2me | solution 1 for Loeffen2008.Bridges.finiteHorizonDividendMajorant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:01:18.057725+00:00
-- url     : https://prove2.me/submissions/ac7465b2-ecf8-49e6-b1a6-2e3c7ffaf0fa

import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_2d.hex_03.Thm_AvramDividend_Classical_ruinTime_stopping_rightCont_filtration
import Theorems.hex_bd.hex_3a.Thm_Loeffen2008_Bridges_compactVerificationCandidate
import Theorems.hex_f2.hex_1d.Thm_Loeffen2008_Bridges_compactDiscountedApproxStep
import Theorems.hex_74.hex_02.Thm_Loeffen2008_Bridges_finiteGridDividendBudget
import Theorems.hex_23.hex_15.Thm_Loeffen2008_Bridges_boundedHorizonFromGridBudgets
import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (q x δ ε : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (T : ℝ≥0) (hT : 0 < T) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (v : ℝ → ℝ) (hv0 : 0 ≤ v 0) (hvnegative : ∀ t < 0, v t = 0)
    (hc : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)))
    (hSup : ∀ t > 0, (X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) ∧ 1 ≤ deriv v t) :
    let α := ENNReal.ofReal (1-ε)
    ∃ U : Ω → ℝ≥0∞, Measurable U ∧
      (∀ ω, α*ENNReal.ofReal (rightLimit D 0 ω) +
        α*(∫⁻ s in {s | 0<s ∧ s ≤ (T:ℝ) ∧ ENNReal.ofReal s < ruinTime X x D ω},
          ENNReal.ofReal (Real.exp (-(q*s))) ∂(dividendMeasure D ω)) ≤ U ω) ∧
      (∫⁻ ω, U ω ∂P) ≤ ENNReal.ofReal (v (x+δ)+ε)+ENNReal.ofReal ((T:ℝ)*(ε+ε)) := by
  classical
  let α : ℝ≥0∞ := ENNReal.ofReal (1-ε)
  let W := fun s : ℝ => ENNReal.ofReal (Real.exp (-(q*s)))
  let ρ := fun k : ℕ => T/((k:ℝ≥0)+1)
  let h := fun k : ℕ => (ρ k : ℝ)
  let n := fun k : ℕ => k+1
  let u := fun k i : ℕ => (i:ℝ≥0)*ρ k
  have hz (k : ℕ) : 0 < (k:ℝ)+1 := by positivity
  have hp (k : ℕ) : 0 < h k := by
    change 0 < (T:ℝ)/((k:ℝ)+1)
    exact div_pos (by exact_mod_cast hT) (hz k)
  have htend : Tendsto h atTop (𝓝 0) := by
    have H₀ : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have H₁ : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp H₀
    simpa [h,ρ,div_eq_mul_inv] using H₁.const_mul (T:ℝ)
  have htend' : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend,Eventually.of_forall hp⟩
  have hu (k : ℕ) : Monotone (u k) := by
    intro i j hij
    change (i:ℝ≥0)*ρ k ≤ (j:ℝ≥0)*ρ k
    gcongr
  have hu0 (k : ℕ) : u k 0 = 0 := by simp [u]
  have hend (k : ℕ) : u k (n k) = T := by
    simp only [u,n,ρ,Nat.cast_add,Nat.cast_one]
    rw [mul_comm,div_mul_cancel₀ _ (by positivity : (k:ℝ≥0)+1 ≠ 0)]
  have hstep (k i : ℕ) : (u k (i+1):ℝ) = (u k i:ℝ)+h k := by
    simp only [u,h,NNReal.coe_mul,Nat.cast_add,Nat.cast_one,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    ring
  have hStepNN (k i : ℕ) : u k (i+1)-u k i = (h k).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (hu k (by omega)),Real.coe_toNNReal _ (hp k).le,hstep]
    ring
  have hRad : Adapted 𝓕 (rightLimit D) := by
    simpa only [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] using
      dividendStrategy_rightLimit_adapted_rightCont D hD.1
  have hRuin (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | (t:ℝ≥0∞)<ruinTime X x D ω} := by
    have HS := ruinTime_stopping_rightCont_filtration X x D hD.1
    have HE : {ω | (t:ℝ≥0∞) < ruinTime X x D ω} =
        {ω | ruinTime X x D ω ≤ (t:ℝ≥0∞)}ᶜ := by
      ext ω
      change ((t:ℝ≥0∞) < ruinTime X x D ω) ↔ ¬ (ruinTime X x D ω ≤ (t:ℝ≥0∞))
      exact not_le.symm
    rw [HE]
    exact Filtration.IsRightContinuous.measurableSet (HS t).compl
  refine Loeffen2008.Bridges.boundedHorizonFromGridBudgets X q x δ hq T D hD hRad hRuin α _ (by simp [α])
    h htend u n hu hu0 hend (fun k i _ => (hstep k i).le) ?_
  intro B hB
  obtain ⟨g,hg,hgC,hgn,hApprox⟩ :=
    Loeffen2008.Bridges.compactVerificationCandidate X q δ B hq hδ (by linarith) v hv0 hvnegative hc hreg hSup ε hε
  have hag : 0 ≤ 1-ε := by linarith
  have hSlope (y z : ℝ) (hy : y ∈ Icc δ B) (hz' : z ∈ Icc δ B) (hyz : y ≤ z) :
      α*ENNReal.ofReal (z-y)+ENNReal.ofReal (g y) ≤ ENNReal.ofReal (g z) := by
    have H : (1-ε)*(z-y) ≤ g z-g y :=
      (convex_Icc δ B).mul_sub_le_image_sub_of_le_deriv hg.continuous.continuousOn
        ((hg.differentiable (by norm_num)).differentiableOn)
        (fun t ht => (hApprox t (interior_subset ht)).2.1) y hy z hz' hyz
    dsimp only [α]
    rw [← ENNReal.ofReal_mul hag,← ENNReal.ofReal_add (mul_nonneg hag (sub_nonneg.mpr hyz)) (hgn y)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have H := Loeffen2008.Bridges.compactDiscountedApproxStep X q δ B ε hq hδ (by linarith) hε.le g hg hgC
    hgn (fun y hy => (hApprox y hy).2.2) ε hε
  have HB : ∀ᶠ k in atTop, ∀ y ∈ Icc δ B, ∀ t ≥ (0:ℝ),
      W (t+h k)*(∫⁻ ω, ENNReal.ofReal (g (y+X.X (h k).toNNReal ω)) ∂P) ≤
        W t*ENNReal.ofReal (g y)+ENNReal.ofReal (h k*(ε+ε)) := htend' H
  filter_upwards [HB] with k HK
  let d := fun i : ℕ => W (u k i:ℝ)
  let err := fun _ : ℕ => ENNReal.ofReal (h k*(ε+ε))
  have hd0 : d 0 = 1 := by simp [d,hu0,W]
  have hG := Loeffen2008.Bridges.finiteGridDividendBudget X x δ B hx hδ hB D hD hRad hRuin (n k) (u k) (hu k) (hu0 k)
    d err hd0 α (fun y => ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg.continuous.measurable)
    hSlope (fun i hi y hy => by
      simpa only [d,err,hstep,hStepNN] using HK y hy (u k i:ℝ) (NNReal.coe_nonneg _))
  have hg0 : ENNReal.ofReal (g (x+δ)) ≤ ENNReal.ofReal (v (x+δ)+ε) :=
    ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hApprox (x+δ) ⟨by linarith,hB⟩).1).2])
  have hErr : (∑ i ∈ Finset.range (n k), err i) = ENNReal.ofReal ((T:ℝ)*(ε+ε)) := by
    rw [show (∑ i ∈ Finset.range (n k), err i) =
      ENNReal.ofReal (∑ _i ∈ Finset.range (n k), h k*(ε+ε)) by
        exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hp k).le (add_nonneg hε.le hε.le))).symm]
    congr 1
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
    have HT := congrArg (fun z : ℝ≥0 => (z:ℝ)) (hend k)
    change (↑(n k):ℝ)*h k=(T:ℝ) at HT
    rw [HT]
  exact hG.trans (add_le_add hg0 (le_of_eq hErr))
