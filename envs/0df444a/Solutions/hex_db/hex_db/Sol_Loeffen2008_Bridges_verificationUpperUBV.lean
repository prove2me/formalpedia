-- Prove2me | solution 1 for Loeffen2008.Bridges.verificationUpperUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:01:03.908621+00:00
-- url     : https://prove2.me/submissions/1e04ed04-6b31-4d23-8957-b453a63c7ed8

import Theorems.hex_ff.hex_ad.Thm_Loeffen2008_Bridges_finiteHorizonDividendMajorant
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (v : ℝ → ℝ) (hv0 : 0 ≤ v 0)
    (hzero : ∀ x < (0 : ℝ), v x = 0)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 2 v (Ioi 0))
    (hHJB : ∀ x > (0 : ℝ), X.GeneratorIntegrable v x ∧
      max (X.generator v x - q * v x) (1 - deriv v x) ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissible X x D) :
    dividendValue X q x D ≤ ENNReal.ofReal (v x) := by
  classical
  have hc := hcont
  have hvnegative := hzero
  have hVariationReg : ContDiffOn ℝ 1 v (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)) :=
    ⟨hreg.of_le (by norm_num),fun _ => hreg⟩
  have hSup (t : ℝ) (ht : 0 < t) :
      (X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) ∧ 1 ≤ deriv v t := by
    obtain ⟨hI,hH⟩ := hHJB t ht
    have hg := (le_max_left _ _).trans hH
    have hD' := (le_max_right _ _).trans hH
    exact ⟨⟨hI,by linarith⟩,by linarith⟩
  let δ := fun k : ℕ => ((k:ℝ)+2)⁻¹
  let ε := fun k : ℕ => δ k^2
  let T := fun k : ℕ => (k:ℝ≥0)+1
  let α := fun k => ENNReal.ofReal (1-ε k)
  let kappa := fun k => ENNReal.ofReal ((1-ε k)⁻¹)
  let W := fun s : ℝ => ENNReal.ofReal (Real.exp (-(q*s)))
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδlt (k : ℕ) : δ k < 1 := by
    dsimp [δ]
    exact (inv_lt_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε (k : ℕ) : 0 < ε k := sq_pos_of_pos (hδ k)
  have hε1 (k : ℕ) : ε k < 1 := by
    dsimp [ε]
    nlinarith [hδ k,hδlt k]
  have hKappaE (k : ℕ) : kappa k*α k = 1 := by
    have H := sub_pos.mpr (hε1 k)
    dsimp [kappa,α]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr H.le),inv_mul_cancel₀ H.ne',ENNReal.ofReal_one]
  let S (ω : Ω) (k : ℕ) : Set ℝ :=
    {s | 0<s ∧ s ≤ (T k:ℝ) ∧ ENNReal.ofReal s < ruinTime X x D ω}
  let cash (k : ℕ) (ω : Ω) :=
    ENNReal.ofReal (rightLimit D 0 ω) + (∫⁻ s in S ω k, W s ∂(dividendMeasure D ω))
  have hMaj (k : ℕ) :
      ∃ U : Ω → ℝ≥0∞, Measurable U ∧ (∀ ω, α k*cash k ω ≤ U ω) ∧
        (∫⁻ ω, U ω ∂P) ≤
          ENNReal.ofReal (v (x+δ k)+ε k)+ENNReal.ofReal ((T k:ℝ)*(ε k+ε k)) := by
    obtain ⟨U,hU,hUL,hUI⟩ :=
      Loeffen2008.Bridges.finiteHorizonDividendMajorant X q x (δ k) (ε k) hq.le hx (hδ k) (hε k) (hε1 k) (T k) (by dsimp [T]; positivity)
      D hD v hv0 hvnegative hc hVariationReg hSup
    exact ⟨U,hU,fun ω => by simpa only [α,cash,mul_add,S,W] using hUL ω,hUI⟩
  choose U hUm hU hUI using hMaj
  let V := fun k ω => kappa k*U k ω
  have hVm (k : ℕ) : Measurable (V k) := measurable_const.mul (hUm k)
  have hV (k : ℕ) (ω : Ω) : cash k ω ≤ V k ω := by
    have H : kappa k*(α k*cash k ω) ≤ V k ω := by dsimp [V]; gcongr; exact hU k ω
    simpa only [← mul_assoc,hKappaE,one_mul] using H
  have hLess (k : ℕ) : (T k:ℝ)*(ε k+ε k) ≤ 2*δ k := by
    have hpos : (k:ℝ)+2 ≠ 0 := by positivity
    have ht : (T k:ℝ) ≤ (k:ℝ)+2 := by simp [T]
    calc
      _ ≤ ((k:ℝ)+2)*(ε k+ε k) := mul_le_mul_of_nonneg_right ht (add_nonneg (hε k).le (hε k).le)
      _ = _ := by dsimp [ε,δ]; field_simp [hpos] <;> ring
  let C := fun k => kappa k*(ENNReal.ofReal (v (x+δ k)+ε k)+ENNReal.ofReal (2*δ k))
  have hVC (k : ℕ) : (∫⁻ ω, V k ω ∂P) ≤ C k := by
    dsimp [V,C]
    rw [lintegral_const_mul _ (hUm k)]
    gcongr
    exact (hUI k).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hLess k)))
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hεlim : Tendsto ε atTop (𝓝 0) := by simpa only [ε,zero_pow (by decide : (2:ℕ) ≠ 0)] using hδlim.pow 2
  have hαlim : Tendsto (fun k => (1:ℝ)-ε k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hεlim
  have hKappalim : Tendsto kappa atTop (𝓝 1) := by
    change Tendsto (ENNReal.ofReal ∘ (fun k : ℕ => ((1:ℝ)-ε k)⁻¹)) atTop (𝓝 1)
    have H := (ENNReal.continuous_ofReal.continuousAt (x := (1:ℝ)⁻¹)).tendsto.comp
      (hαlim.inv₀ (by norm_num : (1:ℝ) ≠ 0))
    simpa only [inv_one,ENNReal.ofReal_one] using H
  have hvlim : Tendsto (fun k => v (x+δ k)) atTop (𝓝 (v x)) := by
    apply (hc x hx).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun k => ?_)⟩
    · simpa only [add_zero] using tendsto_const_nhds.add hδlim
    · exact add_nonneg hx (hδ k).le
  have hVε : Tendsto (fun k => ENNReal.ofReal (v (x+δ k)+ε k)) atTop (𝓝 (ENNReal.ofReal (v x))) := by
    change Tendsto (ENNReal.ofReal ∘ (fun k : ℕ => v (x+δ k)+ε k)) atTop (𝓝 (ENNReal.ofReal (v x)))
    have H := (ENNReal.continuous_ofReal.continuousAt (x := v x+(0:ℝ))).tendsto.comp (hvlim.add hεlim)
    simpa only [add_zero] using H
  have h2δ : Tendsto (fun k => ENNReal.ofReal (2*δ k)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ (fun k : ℕ => 2*δ k)) atTop (𝓝 0)
    have H := (ENNReal.continuous_ofReal.continuousAt (x := 2*(0:ℝ))).tendsto.comp (hδlim.const_mul 2)
    simpa only [mul_zero,ENNReal.ofReal_zero] using H
  have hC : Tendsto C atTop (𝓝 (ENNReal.ofReal (v x))) := by
    simpa only [C,add_zero,one_mul] using
      ENNReal.Tendsto.mul hKappalim (Or.inl one_ne_zero) (hVε.add h2δ) (Or.inr ENNReal.one_ne_top)
  have hMon (ω : Ω) : Monotone (fun k => cash k ω) := by
    intro i j hj
    have ht : (T i:ℝ) ≤ (T j:ℝ) := by dsimp [T]; gcongr
    have HS : S ω i ⊆ S ω j := fun _ h => ⟨h.1,h.2.1.trans ht,h.2.2⟩
    exact add_le_add le_rfl (lintegral_mono' (Measure.restrict_mono HS le_rfl) le_rfl)
  have hFull (ω : Ω) :
      (∫⁻ s in paymentTimes (ruinTime X x D ω), W s ∂(dividendMeasure D ω)) = ⨆ k, cash k ω := by
    let μ := dividendMeasure D ω
    let E := fun k : ℕ => ({0} : Set ℝ) ∪ S ω k
    have hSm (k : ℕ) : MeasurableSet (S ω k) := by
      have ES : S ω k = Ioc 0 (T k:ℝ) ∩ {s : ℝ | ENNReal.ofReal s < ruinTime X x D ω} := by
        ext t; simp only [S,mem_inter_iff,mem_Ioc,mem_setOf_eq,and_assoc]
      rw [ES]
      exact measurableSet_Ioc.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    have hEm (k : ℕ) : MeasurableSet (E k) := (measurableSet_singleton 0).union (hSm k)
    have hPay : paymentTimes (ruinTime X x D ω) = ⋃ k, E k := by
      ext s
      simp only [paymentTimes,mem_setOf_eq,mem_iUnion,E,mem_union,mem_singleton_iff]
      constructor
      · rintro ⟨h0,hz|hl⟩
        · exact ⟨0,Or.inl hz⟩
        · by_cases hz : s=0
          · exact ⟨0,Or.inl hz⟩
          · obtain ⟨k,hk⟩ := exists_nat_ge s
            exact ⟨k,Or.inr ⟨lt_of_le_of_ne h0 (Ne.symm hz),by dsimp [T]; simp; linarith,hl⟩⟩
      · rintro ⟨k,hz|hl⟩
        · exact ⟨hz.ge,Or.inl hz⟩
        · exact ⟨hl.1.le,Or.inr hl.2.2⟩
    have hd (k : ℕ) : (∫⁻ s in E k, W s ∂μ) = cash k ω := by
      rw [lintegral_union (hSm k) (by
        rw [disjoint_singleton_left]; intro hs; exact lt_irrefl _ hs.1),lintegral_singleton]
      have HS := dividendMeasure_singleton_eq_rightLimit_sub D hD.1 ω 0
      simpa only [W,mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul,μ,
        NNReal.coe_zero,hD.1.1 ω,sub_zero,cash] using
        congrArg (fun z => z + ∫⁻ s in S ω k, W s ∂μ) HS
    let J := fun k => (E k).indicator W
    have hJM (k : ℕ) : Measurable (J k) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (by fun_prop)).measurable).indicator (hEm k)
    have hE_mono : Monotone E := by
      intro i j hij t ht
      rcases ht with H|H
      · exact Or.inl H
      · have ht' : (T i:ℝ) ≤ (T j:ℝ) := by dsimp [T]; gcongr
        exact Or.inr ⟨H.1,H.2.1.trans ht',H.2.2⟩
    have hJmono : Monotone J := by
      intro i j hij t
      exact indicator_le_indicator_of_subset (hE_mono hij) (fun _ => zero_le) _
    have hJeq (t : ℝ) : (paymentTimes (ruinTime X x D ω)).indicator W t = ⨆ k, J k t := by
      by_cases HT : t ∈ paymentTimes (ruinTime X x D ω)
      · obtain ⟨k,hk⟩ := mem_iUnion.mp (hPay ▸ HT)
        rw [indicator_of_mem HT]
        apply le_antisymm
        · have HH : J k t = W t := indicator_of_mem hk _
          rw [← HH]
          exact le_iSup (fun k => J k t) k
        · exact iSup_le (fun k => indicator_le_self' (fun _ _ => zero_le) _)
      · rw [indicator_of_notMem HT]
        apply le_antisymm zero_le
        apply iSup_le
        intro k
        exact le_of_eq (indicator_of_notMem (fun hk => HT (hPay.symm ▸ mem_iUnion.mpr ⟨k,hk⟩)) _)
    change (∫⁻ s in paymentTimes (ruinTime X x D ω), W s ∂μ) = _
    have hm : MeasurableSet (paymentTimes (ruinTime X x D ω)) := hPay.symm ▸ MeasurableSet.iUnion hEm
    rw [← lintegral_indicator hm]
    simp_rw [hJeq,lintegral_iSup hJM hJmono]
    congr 1
    funext k
    rw [show J k = (E k).indicator W from rfl,lintegral_indicator (hEm k),hd]
  have hPoint (ω : Ω) :
      (∫⁻ s in paymentTimes (ruinTime X x D ω), W s ∂(dividendMeasure D ω)) ≤
        liminf (fun k => V k ω) atTop := by
    rw [hFull]
    apply iSup_le
    intro j
    apply le_liminf_of_le (hf := by isBoundedDefault)
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (hMon ω hk).trans (hV k ω)
  unfold dividendValue
  exact ((lintegral_mono hPoint).trans (lintegral_liminf_le hVm)).trans
    ((liminf_le_liminf (Eventually.of_forall hVC)).trans_eq hC.liminf_eq)
