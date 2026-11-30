-- Prove2me | solution 1 for DeepMDP.bisimulation_metric_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:31:43.719642+00:00
-- url     : https://prove2.me/submissions/00481899-c5ca-4d29-b9f5-4997ba0f3973

import Mathlib
import Definitions.hex_f5.hex_88.Def_DeepMDP_Basic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DeepMDP

theorem _root_.solution {S Sb A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    [MetricSpace Sb] [MeasurableSpace Sb] [BorelSpace Sb] [SecondCountableTopology Sb]
    [CompleteSpace Sb]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (R : S → A → ℝ) (P : A → Kernel S S) (Rb : Sb → A → ℝ) (Pb : A → Kernel Sb Sb) (γ : ℝ)
    (φ : S → Sb) (hM : IsMDP R P γ) (hMb : IsMDP Rb Pb γ)
    (KRb KPb : ℝ≥0) (hLip : IsLipschitzMDP Rb Pb KRb KPb) (hA1 : γ * (KPb : ℝ) < 1) (s₁ s₂ : S) :
    bisimMetric R (fun s a => P a s) γ s₁ s₂ ≤
      ENNReal.ofReal ((1 - γ) * KRb / (1 - γ * KPb)) * edist (φ s₁) (φ s₂) +
        2 * (rewardLossGlobal R Rb φ +
          ENNReal.ofReal γ * transLossGlobal P Pb φ * ENNReal.ofReal (KRb / (1 - γ * KPb))) := by
  classical
  haveI : Nonempty Sb := ⟨φ s₁⟩
  haveI : Nonempty S := ⟨s₁⟩
  have liftTriple (μ : Measure (Sb × Sb)) [IsProbabilityMeasure μ] (c : Measure (Sb × Sb))
      (f : (Sb × Sb) → Sb) (hf : Measurable f) (hc : c.map Prod.fst = μ.map f) :
      ∃ p : Measure ((Sb × Sb) × Sb), p.map Prod.fst = μ ∧
        p.map (fun z => (f z.1, z.2)) = c := by
    haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.symm ▸ inferInstanceAs (IsProbabilityMeasure (μ.map f))
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    let κ := c.condKernel
    let p := μ.compProd (κ.comap f hf)
    let g := fun z : (Sb × Sb) × Sb => (f z.1, z.2)
    have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
    refine ⟨p, Measure.fst_compProd _ _, ?_⟩
    change p.map g = c
    calc
      _ = (μ.map f).compProd κ := by
        apply Measure.ext_prod
        intro u v hu hv
        rw [Measure.map_apply hg (hu.prod hv)]
        change p ((f ⁻¹' u) ×ˢ v) = _
        rw [show p = μ.compProd (κ.comap f hf) from rfl, Measure.compProd_apply_prod (hf hu) hv,
          Measure.compProd_apply_prod hu hv, setLIntegral_map hu (κ.measurable_coe hv) hf]
        rfl
      _ = c := by rw [← hc]; exact c.disintegrate _
  let cost := fun c : Measure (Sb × Sb) => ∫⁻ z, edist z.1 z.2 ∂c
  have mcost : Measurable (fun z : Sb × Sb => edist z.1 z.2) := by fun_prop
  have triangle (μ ν η : Measure Sb) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      [IsProbabilityMeasure η] : wasserstein μ η ≤ wasserstein μ ν + wasserstein ν η := by
    unfold wasserstein transportCost
    simp only [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf₂ fun d hd => le_iInf₂ fun c hc => ?_
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.1.symm ▸ inferInstanceAs (IsProbabilityMeasure μ)
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    obtain ⟨p, hfirst, hlast⟩ := liftTriple c d Prod.snd measurable_snd (hd.1.trans hc.2.symm)
    let g := fun z : (Sb × Sb) × Sb => (z.1.1,z.2)
    let k := fun z : (Sb × Sb) × Sb => (z.1.2,z.2)
    have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hk : Measurable k := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have join : IsCoupling μ η (p.map g) := by
      constructor
      · rw [Measure.map_map measurable_fst hg, ← hc.1, ← hfirst, Measure.map_map measurable_fst measurable_fst]
        rfl
      · rw [Measure.map_map measurable_snd hg, ← hd.2, ← hlast,
          Measure.map_map measurable_snd hk]
        rfl
    refine (iInf₂_le (p.map g) join).trans ?_
    rw [lintegral_map mcost hg]
    calc
      _ ≤ ∫⁻ z, edist z.1.1 z.1.2 + edist z.1.2 z.2 ∂p :=
        lintegral_mono fun z => edist_triangle z.1.1 z.1.2 z.2
      _ = cost c + cost d := by
        rw [lintegral_add_left (f := fun z : (Sb × Sb) × Sb => edist z.1.1 z.1.2) (by fun_prop)]
        unfold cost
        rw [← hfirst, ← hlast, lintegral_map mcost measurable_fst, lintegral_map mcost hk]
  have liftOrig (μ : Measure (S)) [IsProbabilityMeasure μ] (c : Measure (Sb × Sb))
      (f : (S) → Sb) (hf : Measurable f) (hc : c.map Prod.fst = μ.map f) :
      ∃ p : Measure ((S) × Sb), p.map Prod.fst = μ ∧
        p.map (fun z => (f z.1, z.2)) = c := by
    haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.symm ▸ inferInstanceAs (IsProbabilityMeasure (μ.map f))
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    let κ := c.condKernel
    let p := μ.compProd (κ.comap f hf)
    let g := fun z : (S) × Sb => (f z.1, z.2)
    have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
    refine ⟨p, Measure.fst_compProd _ _, ?_⟩
    change p.map g = c
    calc
      _ = (μ.map f).compProd κ := by
        apply Measure.ext_prod
        intro u v hu hv
        rw [Measure.map_apply hg (hu.prod hv)]
        change p ((f ⁻¹' u) ×ˢ v) = _
        rw [show p = μ.compProd (κ.comap f hf) from rfl, Measure.compProd_apply_prod (hf hu) hv,
          Measure.compProd_apply_prod hu hv, setLIntegral_map hu (κ.measurable_coe hv) hf]
        rfl
      _ = c := by rw [← hc]; exact c.disintegrate _
  have liftBack (μ : Measure (S)) [IsProbabilityMeasure μ] (c : Measure (Sb × S))
      (f : (S) → Sb) (hf : Measurable f) (hc : c.map Prod.fst = μ.map f) :
      ∃ p : Measure ((S) × S), p.map Prod.fst = μ ∧
        p.map (fun z => (f z.1, z.2)) = c := by
    haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.symm ▸ inferInstanceAs (IsProbabilityMeasure (μ.map f))
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    let κ := c.condKernel
    let p := μ.compProd (κ.comap f hf)
    let g := fun z : (S) × S => (f z.1, z.2)
    have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
    refine ⟨p, Measure.fst_compProd _ _, ?_⟩
    change p.map g = c
    calc
      _ = (μ.map f).compProd κ := by
        apply Measure.ext_prod
        intro u v hu hv
        rw [Measure.map_apply hg (hu.prod hv)]
        change p ((f ⁻¹' u) ×ˢ v) = _
        rw [show p = μ.compProd (κ.comap f hf) from rfl, Measure.compProd_apply_prod (hf hu) hv,
          Measure.compProd_apply_prod hu hv, setLIntegral_map hu (κ.measurable_coe hv) hf]
        rfl
      _ = c := by rw [← hc]; exact c.disintegrate _
  haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
  haveI (b : A) : IsMarkovKernel (Pb b) := hMb.2.1 b
  haveI (t : S) (b : A) : IsProbabilityMeasure (embedTrans P φ t b) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  let F := ENNReal.ofReal (1-γ)
  let G := ENNReal.ofReal γ
  let d := (KRb : ℝ)/(1-γ*KPb)
  let D := ENNReal.ofReal d
  let k := F*D
  let L := rewardLossGlobal R Rb φ
  let T := transLossGlobal P Pb φ
  let E := L + G*T*D
  have f0 := (sub_pos.mpr hMb.1.2).le
  have d0 : 0 ≤ d := div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr hA1).le
  have fg : F+G=1 := by
    rw [show F+G=ENNReal.ofReal (1-γ)+ENNReal.ofReal γ from rfl, ← ENNReal.ofReal_add f0 hMb.1.1]
    simp
  have hDreal : (KRb : ℝ)+γ*d*KPb=d := by
    dsimp [d]
    field_simp [ne_of_gt (sub_pos.mpr hA1)]
    <;> ring
  have hk : F*(KRb : ℝ≥0∞) + G*k*KPb=k := by
    have h := congrArg ENNReal.ofReal hDreal
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg hMb.1.1 d0) (NNReal.coe_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg hMb.1.1 d0), ENNReal.ofReal_mul hMb.1.1,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
    change ↑KRb + G*D*↑KPb = D at h
    calc
      _ = F*((KRb : ℝ≥0∞)+G*D*KPb) := by dsimp [k]; ring
      _ = _ := by rw [h]
  have hE : F*L+G*E+G*k*T=E := by
    calc
      _ = (F+G)*L+(F+G)*(G*T*D) := by dsimp [E,k]; ring
      _ = _ := by rw [fg,one_mul,one_mul]
  have kFin : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have scale (u v : Sb) : ENNReal.ofReal ((1-γ)*KRb/(1-γ*KPb))*edist u v = k*edist u v := by
    rw [mul_div_assoc, ENNReal.ofReal_mul f0]
  have reverse (μ ν : Measure Sb) : wasserstein ν μ ≤ wasserstein μ ν := by
    refine le_iInf₂ fun c (hc : IsCoupling μ ν c) => ?_
    have hc' : IsCoupling ν μ (c.map Prod.swap) := by
      constructor
      · rw [Measure.map_map measurable_fst measurable_swap]; exact hc.2
      · rw [Measure.map_map measurable_snd measurable_swap]; exact hc.1
    refine (iInf₂_le (c.map Prod.swap) hc').trans_eq ?_
    rw [lintegral_map mcost measurable_swap]
    exact lintegral_congr fun z => edist_comm z.2 z.1
  have iter (n : ℕ) (t u : S) :
      bisimIter R (fun x b => P b x) γ n t u ≤ 2*E+k*edist (φ t) (φ u) := by
    induction n generalizing t u with
    | zero => exact bot_le
    | succ n ih =>
      apply iSup_le
      intro b
      let μ := embedTrans P φ u b
      let ν := embedTrans P φ t b
      have transition : wasserstein μ ν ≤ 2*T+(KPb : ℝ≥0∞)*edist (φ t) (φ u) := by
        have h₁ : wasserstein μ (Pb b (φ u)) ≤ T := le_iSup₂_of_le u b le_rfl
        have h₂ : wasserstein ν (Pb b (φ t)) ≤ T := le_iSup₂_of_le t b le_rfl
        refine (triangle μ (Pb b (φ u)) ν).trans ?_
        refine (add_le_add h₁ ((triangle _ (Pb b (φ t)) _).trans
          (add_le_add ((hLip b).2 _ _) ((reverse ν _).trans h₂)))).trans_eq ?_
        rw [edist_comm (φ u),two_mul]
        ac_rfl
      have along (c : Measure (Sb × Sb)) (hc : IsCoupling μ ν c) :
          transportCost (bisimIter R (fun x b => P b x) γ n) (P b t) (P b u) ≤ 2*E+k*cost c := by
        obtain ⟨p,hp,hpm⟩ := liftOrig (P b u) c φ Measurable.of_discrete hc.1
        let g := fun z : S × Sb => (φ z.1,z.2)
        have hg : Measurable g := (Measurable.of_discrete.comp measurable_fst).prodMk measurable_snd
        have hν : (p.map Prod.swap).map Prod.fst = (P b t).map φ := by
          rw [Measure.map_map measurable_fst measurable_swap]
          change p.map Prod.snd = ν
          rw [← hc.2, ← hpm, Measure.map_map measurable_snd hg]
          rfl
        obtain ⟨q,hq,hqm⟩ := liftBack (P b t) (p.map Prod.swap) φ Measurable.of_discrete hν
        let g' := fun z : S × S => (φ z.1,z.2)
        have hg' : Measurable g' := Measurable.of_discrete
        have hq' : IsCoupling (P b t) (P b u) q := by
          refine ⟨hq, ?_⟩
          have h := congrArg (Measure.map Prod.snd) hqm
          rw [Measure.map_map measurable_snd hg', Measure.map_map measurable_snd measurable_swap] at h
          exact h.trans hp
        haveI : IsProbabilityMeasure (q.map Prod.fst) := hq.symm ▸ inferInstanceAs (IsProbabilityMeasure (P b t))
        haveI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_of_map Prod.fst
        refine (iInf₂_le q hq').trans ((lintegral_mono (μ := q) fun z => ih z.1 z.2).trans_eq ?_)
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ kFin, lintegral_const,
          measure_univ, mul_one]
        congr 2
        have hm : Measurable (fun z : Sb × S => edist z.1 (φ z.2)) :=
          measurable_fst.edist (Measurable.of_discrete.comp measurable_snd)
        calc
          _ = ∫⁻ z, edist z.1 (φ z.2) ∂(p.map Prod.swap) := by rw [← hqm, lintegral_map hm hg']
          _ = ∫⁻ z, edist z.2 (φ z.1) ∂p := lintegral_map hm measurable_swap
          _ = cost c := by
            unfold cost
            rw [← hpm, lintegral_map mcost hg]
            exact lintegral_congr fun z => edist_comm _ _
      have tc : transportCost (bisimIter R (fun x b => P b x) γ n) (P b t) (P b u) ≤ 2*E+k*wasserstein μ ν := by
        by_cases h : k=0
        · simpa only [h,zero_mul] using along (μ.prod ν) ⟨Measure.fst_prod,Measure.snd_prod⟩
        · unfold wasserstein transportCost
          simp only [ENNReal.mul_iInf_of_ne h kFin, ENNReal.add_iInf]
          exact le_iInf₂ along
      have rew : edist (R t b) (R u b) ≤ 2*L+(KRb : ℝ≥0∞)*edist (φ t) (φ u) := by
        have h (z : S) : edist (R z b) (Rb (φ z) b) ≤ L := by
          rw [edist_dist, Real.dist_eq]; exact le_iSup₂_of_le z b le_rfl
        refine (edist_triangle4 _ (Rb (φ t) b) (Rb (φ u) b) _).trans ?_
        rw [edist_comm (Rb (φ u) b) (R u b)]
        refine (add_le_add (add_le_add (h t) ((hLip b).1 _ _)) (h u)).trans_eq ?_
        rw [two_mul]; ac_rfl
      change ENNReal.ofReal ((1-γ)*|R t b-R u b|)+G*_ ≤ _
      rw [ENNReal.ofReal_mul f0, ← Real.dist_eq, ← edist_dist]
      calc
        _ ≤ F*(2*L+(KRb : ℝ≥0∞)*edist (φ t) (φ u))+G*(2*E+k*(2*T+(KPb : ℝ≥0∞)*edist (φ t) (φ u))) :=
          add_le_add (mul_le_mul_right rew _) (mul_le_mul_right (tc.trans
            (add_le_add_right (mul_le_mul_right transition _) _)) _)
        _ = 2*(F*L+G*E+G*k*T)+(F*(KRb : ℝ≥0∞)+G*k*KPb)*edist (φ t) (φ u) := by ring
        _ = _ := by rw [hk,hE]
  rw [scale,add_comm]
  exact iSup_le fun n => iter n s₁ s₂

end DeepMDP
