-- Prove2me | solution 1 for CoVaRMC.Batching.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:29:49.384038+00:00
-- url     : https://prove2.me/submissions/afc5a4ce-2378-4bc8-9ed9-2eb00cc804e3

import Mathlib
import Definitions.hex_16.hex_8c.Def_CoVaRMC_Batching_Setting
import Definitions.hex_36.hex_0a.Def_CoVaRMC_Batching_Supplement_Model

open MeasureTheory ProbabilityTheory Filter Topology

open CoVaRMC
open CoVaRMC.Batching
open CoVaRMC.Batching.Supplement

/-- Lemma 6, p. 20: under Assumptions 1 and 2, for `y ∈ 𝒴`,
`E[Q(y, ṽ_α) | ṽ_α] → E[Q(y, v_α)]` and `E[Q(ṽ_α) | ṽ_α] → E[Q(v_α)]` w.p.1 as `n₁ → ∞`; by
independence of the two stages the conditional expectations are `x ↦ E[Q(y, x)]` and
`x ↦ E[Q(x)]` evaluated at `x = ṽ_α`. -/
theorem solution {d' : ℕ} (M : DeltaGamma d') (hγ : 0 < M.γ1d)
    (D : JointDensity) (Fc : ℝ → ℝ → ℝ) (α β : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (v c : ℝ) (𝒳 𝒴 : Set ℝ) (hFc : IsCondCDFVersion D Fc) (hA1 : Assumption1 D Fc v c 𝒳 𝒴)
    (hv : D.FX v = α) (hc : Fc c v = β) (hlaw : lawXY M = D.law) (hA2 : Assumption2 M 𝒴)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z1 : ℕ → Ω → (Fin d' → ℝ) × ℝ) (W2 : ℕ → Ω → Fin d' → ℝ) (hS : IsTwoStageSample P Z1 W2) :
    ∀ y ∈ 𝒴, ∀ᵐ ω ∂P,
      Tendsto (fun n1 => EQy M y (vTilde M Z1 α n1 ω)) atTop (𝓝 (EQy M y v)) ∧
      Tendsto (fun n1 => EQ M (vTilde M Z1 α n1 ω)) atTop (𝓝 (EQ M v)) := by
        -- combinatorics of order statistics
        have hord : ∀ (N : ℕ) (x : Fin N → ℝ) (k : Fin N) (t : ℝ),
            ImpactInvesting.Portfolio.orderStat x k ≤ t ↔
              k.val < (Finset.univ.filter fun i => x i ≤ t).card := by
          intro N x k t
          have hcard : (Finset.univ.filter fun j => x (Tuple.sort x j) ≤ t).card
              = (Finset.univ.filter fun i => x i ≤ t).card := by
            apply Finset.card_equiv (Tuple.sort x)
            simp
          have hmono := Tuple.monotone_sort x
          unfold ImpactInvesting.Portfolio.orderStat
          rw [← hcard]
          constructor
          · intro h
            have hsub : Finset.Iic k ⊆ Finset.univ.filter fun j => x (Tuple.sort x j) ≤ t := by
              intro j hj
              simp only [Finset.mem_Iic] at hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact le_trans (hmono hj) h
            have := Finset.card_le_card hsub
            rw [Fin.card_Iic] at this
            omega
          · intro h
            by_contra hlt
            push_neg at hlt
            have hsub : (Finset.univ.filter fun j => x (Tuple.sort x j) ≤ t) ⊆ Finset.Iio k := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp only [Finset.mem_Iio]
              by_contra hjk
              push_neg at hjk
              have := hmono hjk
              simp only [Function.comp] at this
              linarith
            have := Finset.card_le_card hsub
            rw [Fin.card_Iio] at this
            omega
        obtain ⟨Xs, hXs⟩ : ∃ Xs : ℕ → Ω → ℝ, Xs = fun i ω => M.X (Z1 i ω).1 (Z1 i ω).2 := ⟨_, rfl⟩
        have hXc : Continuous (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) := by
          unfold DeltaGamma.X DeltaGamma.xi1; fun_prop
        have hXm : Measurable (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) := hXc.measurable
        have hXm2 : Measurable (fun q : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) => M.X q.1.1 q.1.2) :=
          hXm.comp measurable_fst
        have hZm : ∀ i, Measurable (Z1 i) := fun i => (hS.1 i).fst
        have hXsm : ∀ i, Measurable (Xs i) := fun i => by
          rw [hXs]
          exact hXm.comp (hZm i)
        have hstdW : IsProbabilityMeasure (stdW d') := by unfold stdW; infer_instance
        have hYc : Continuous (fun q : (Fin d' → ℝ) × ℝ => M.Y q.1 q.2) := by
          unfold DeltaGamma.Y DeltaGamma.eta; fun_prop
        have hmap0 : P.map (Xs 0) = D.law.map Prod.fst := by
          have h1 : Xs 0 = (fun q : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) => M.X q.1.1 q.1.2) ∘
              (fun ω => (Z1 0 ω, W2 0 ω)) := by rw [hXs]; rfl
          rw [h1, ← Measure.map_map hXm2 (hS.1 0), hS.2.2 0, ← hlaw]
          have h2 : (fun q : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) => M.X q.1.1 q.1.2) =
              (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) ∘ Prod.fst := rfl
          rw [h2, ← Measure.map_map hXm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
          unfold lawXY
          rw [Measure.map_map measurable_fst (hXc.measurable.prodMk hYc.measurable)]
          rfl
        have hP : ∀ s : Set ℝ, MeasurableSet s → P (Xs 0 ⁻¹' s) = D.law (s ×ˢ Set.univ) := by
          intro s hs
          rw [← Measure.map_apply (hXsm 0) hs, hmap0, Measure.map_apply measurable_fst hs, Set.prod_univ]
        -- facts about F_X
        have hfint : Integrable D.fX := D.integrable.integral_prod_left
        have hfXnn : ∀ x, 0 ≤ D.fX x := fun x => integral_nonneg fun y => D.nonneg _
        have hFXlaw : ∀ t, D.law (Set.Iic t ×ˢ Set.univ) = ENNReal.ofReal (D.FX t) := by
          intro t
          unfold JointDensity.law
          rw [withDensity_apply _ (measurableSet_Iic.prod MeasurableSet.univ),
            ← ofReal_integral_eq_lintegral_ofReal D.integrable.integrableOn
              (ae_of_all _ D.nonneg)]
          congr 1
          rw [Measure.volume_eq_prod, setIntegral_prod _ D.integrable.integrableOn]
          simp only [Measure.restrict_univ]
          rfl
        have hFXnn : ∀ t, 0 ≤ D.FX t := fun t => setIntegral_nonneg measurableSet_Iic fun x _ => hfXnn x
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA1.1 v hA1.2.1
        have hpos : ∀ x ∈ 𝒳, 0 < D.fX x := hA1.2.2.2.2.2.1
        have hup : ∀ r, 0 < r → r < δ → α < D.FX (v + r) := by
          intro r hr hrδ
          have h := intervalIntegral.integral_Iic_sub_Iic (f := D.fX) (μ := volume) (a := v) (b := v + r)
            hfint.integrableOn hfint.integrableOn
          have h2 : 0 < ∫ x in v..v + r, D.fX x := by
            apply intervalIntegral.intervalIntegral_pos_of_pos_on (hfint.intervalIntegrable)
            · intro x hx
              apply hpos; apply hball
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
            · linarith
          unfold JointDensity.FX at hv ⊢
          linarith
        have hdown : ∀ r, 0 < r → r < δ → D.FX (v - r) < α := by
          intro r hr hrδ
          have h := intervalIntegral.integral_Iic_sub_Iic (f := D.fX) (μ := volume) (a := v - r) (b := v)
            hfint.integrableOn hfint.integrableOn
          have h2 : 0 < ∫ x in v - r..v, D.fX x := by
            apply intervalIntegral.intervalIntegral_pos_of_pos_on (hfint.intervalIntegrable)
            · intro x hx
              apply hpos; apply hball
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
            · linarith
          unfold JointDensity.FX at hv ⊢
          linarith
        -- strong law for the indicators
        have hslln : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
            ∑ i ∈ Finset.range n, (if Xs i ω ≤ t then (1 : ℝ) else 0)) atTop (𝓝 (D.FX t)) := by
          intro t
          let g : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) → ℝ :=
            fun q => if M.X q.1.1 q.1.2 ≤ t then (1 : ℝ) else 0
          have hg : Measurable g :=
            Measurable.ite (measurableSet_le hXm2 measurable_const) measurable_const measurable_const
          have hI : ∀ i, (fun ω => if Xs i ω ≤ t then (1 : ℝ) else 0) =
              g ∘ (fun ω => (Z1 i ω, W2 i ω)) := by
            intro i; rw [hXs]; rfl
          have hind := hS.2.1.comp (fun _ => g) (fun _ => hg)
          have hid : ∀ i, IdentDistrib (fun ω => (Z1 i ω, W2 i ω)) (fun ω => (Z1 0 ω, W2 0 ω)) P P :=
            fun i => ⟨(hS.1 i).aemeasurable, (hS.1 0).aemeasurable, by rw [hS.2.2 i, hS.2.2 0]⟩
          have hint : Integrable (g ∘ (fun ω => (Z1 0 ω, W2 0 ω))) P := by
            apply Integrable.of_bound (C := 1) (hg.comp (hS.1 0)).aestronglyMeasurable
            refine ae_of_all _ fun ω => ?_
            simp only [Function.comp, g]
            split_ifs <;> simp
          have h := strong_law_ae (fun i => g ∘ (fun ω => (Z1 i ω, W2 i ω))) hint
            (fun i j hij => hind.indepFun hij) (fun i => (hid i).comp hg)
          have hE : P[g ∘ (fun ω => (Z1 0 ω, W2 0 ω))] = D.FX t := by
            rw [← hI 0]
            have : (fun ω => if Xs 0 ω ≤ t then (1 : ℝ) else 0) =
                (Xs 0 ⁻¹' Set.Iic t).indicator 1 := by
              funext ω
              by_cases hh : Xs 0 ω ≤ t
              · rw [if_pos hh, Set.indicator_of_mem (show ω ∈ Xs 0 ⁻¹' Set.Iic t from hh)]; rfl
              · rw [if_neg hh, Set.indicator_of_notMem (show ω ∉ Xs 0 ⁻¹' Set.Iic t from hh)]
            rw [this, integral_indicator_one ((hXsm 0) measurableSet_Iic), measureReal_def,
              hP _ measurableSet_Iic, hFXlaw, ENNReal.toReal_ofReal (hFXnn t)]
          rw [hE] at h
          filter_upwards [h] with ω hω
          convert hω using 4 with n
          exact congrFun (hI _) ω
        have hcard : ∀ (n : ℕ) (ω : Ω) (t : ℝ),
            (((Finset.univ.filter fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2 ≤ t).card : ℕ) : ℝ) =
              ∑ i ∈ Finset.range n, (if Xs i ω ≤ t then (1 : ℝ) else 0) := by
          intro n ω t
          rw [hXs, Finset.card_filter,
            Fin.sum_univ_eq_sum_range (fun i => if M.X (Z1 i ω).1 (Z1 i ω).2 ≤ t then 1 else 0) n]
          push_cast
          rfl
        intro y hy
        have hall : ∀ᵐ ω ∂P, ∀ m : ℕ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              (if Xs i ω ≤ v + 1 / ((m : ℝ) + 1) then (1 : ℝ) else 0)) atTop
              (𝓝 (D.FX (v + 1 / ((m : ℝ) + 1)))) ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              (if Xs i ω ≤ v - 1 / ((m : ℝ) + 1) then (1 : ℝ) else 0)) atTop
              (𝓝 (D.FX (v - 1 / ((m : ℝ) + 1)))) :=
          ae_all_iff.2 fun m => (hslln _).and (hslln _)
        filter_upwards [hall] with ω hω
        have hconv : Tendsto (fun n => vTilde M Z1 α n ω) atTop (𝓝 v) := by
          rw [Metric.tendsto_atTop]
          intro e he
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min he hδ)
          have hr0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
          have hb := hup _ hr0 (hm.trans_le (min_le_right _ _))
          have ha := hdown _ hr0 (hm.trans_le (min_le_right _ _))
          obtain ⟨hb', ha'⟩ := hω m
          have e1 := hb'.eventually (lt_mem_nhds hb)
          have e2 := ha'.eventually (gt_mem_nhds ha)
          obtain ⟨N, hN⟩ := (e1.and (e2.and (eventually_gt_atTop 0))).exists_forall_of_atTop
          refine ⟨N, fun n hn => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hN n hn
          rw [smul_eq_mul, ← hcard] at h1 h2
          have hnpos : (0 : ℝ) < n := by exact_mod_cast h3
          set cb := (Finset.univ.filter fun i : Fin n =>
            M.X (Z1 i ω).1 (Z1 i ω).2 ≤ v + 1 / ((m : ℝ) + 1)).card with hcb
          set ca := (Finset.univ.filter fun i : Fin n =>
            M.X (Z1 i ω).1 (Z1 i ω).2 ≤ v - 1 / ((m : ℝ) + 1)).card with hca
          have h1' : α * n < cb := by
            have := mul_lt_mul_of_pos_left h1 hnpos
            rwa [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul, mul_comm] at this
          have h2' : (ca : ℝ) < α * n := by
            have := mul_lt_mul_of_pos_left h2 hnpos
            rwa [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul, mul_comm] at this
          have hαn : 0 < α * n := mul_pos hα.1 hnpos
          have hαn1 : α * n < n := by nlinarith [hα.2]
          have hcb1 : ⌈α * n⌉₊ ≤ cb := Nat.ceil_le.2 h1'.le
          have hcbpos : 0 < cb := by exact_mod_cast hαn.trans h1'
          have hca1 : ca < ⌈α * n⌉₊ := by exact_mod_cast h2'.trans_le (Nat.le_ceil _)
          have hca2 : ca < n := by exact_mod_cast h2'.trans hαn1
          unfold vTilde
          rw [dif_pos h3]
          have hk : (CoVaRMC.Batching.rankIdx α n h3).val = min (⌈α * n⌉₊ - 1) (n - 1) := rfl
          have hub := (hord _ (fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2)
            (CoVaRMC.Batching.rankIdx α n h3) (v + 1 / ((m : ℝ) + 1))).2 (by rw [hk]; omega)
          have hlb : ¬ ImpactInvesting.Portfolio.orderStat (fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2)
              (CoVaRMC.Batching.rankIdx α n h3) ≤ v - 1 / ((m : ℝ) + 1) := by
            intro h
            have := (hord _ _ _ _).1 h
            rw [hk] at this
            omega
          push_neg at hlb
          have hme := hm.trans_le (min_le_left e δ)
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        exact ⟨((hA2.2.2.2.2 y hy).1.continuous.tendsto v).comp hconv,
          (hA2.2.2.1.continuous.tendsto v).comp hconv⟩
