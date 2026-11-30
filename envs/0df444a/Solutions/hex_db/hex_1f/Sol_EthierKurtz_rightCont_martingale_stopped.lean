-- Prove2me | solution 1 for EthierKurtz.rightCont_martingale_stopped
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:45:34.823857+00:00
-- url     : https://prove2.me/submissions/ba136650-fb21-467a-97f7-6180eb6125a1

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.OSTaux

noncomputable def dy (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌈(u : ℝ) * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k
noncomputable def fl (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌊(u : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k

lemma fl_le (k : ℕ) (t : ℝ≥0) : fl k t ≤ t := by
  rw [fl, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma dy_le_iff (k : ℕ) (x t : ℝ≥0) : dy k x ≤ t ↔ x ≤ fl k t := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [dy, fl, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ h2, le_div_iff₀ h2]
  constructor
  · intro h
    have h1 : ⌈(x : ℝ) * 2 ^ k⌉₊ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := Nat.le_floor h
    calc (x : ℝ) * 2 ^ k ≤ ⌈(x : ℝ) * 2 ^ k⌉₊ := Nat.le_ceil _
      _ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := by exact_mod_cast h1
  · intro h
    have h1 : ⌈(x : ℝ) * 2 ^ k⌉₊ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ :=
      Nat.ceil_le.2 h
    calc (⌈(x : ℝ) * 2 ^ k⌉₊ : ℝ) ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := by exact_mod_cast h1
      _ ≤ (t : ℝ) * 2 ^ k := Nat.floor_le (by positivity)

lemma le_dy (k : ℕ) (x : ℝ≥0) : x ≤ dy k x := by
  rw [dy, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma dy_tendsto (u : ℝ≥0) :
    Tendsto (fun m : ℕ => dy m u) atTop (𝓝[Set.Ici u] u) := by
  have hle : ∀ m, (dy m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [dy]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (le_dy · u)⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => NNReal.coe_le_coe.2 (le_dy m u)) hle
  have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using this

/-- dyadic upper approximation of a `WithTop` time -/
noncomputable def dyT (k : ℕ) (τ : WithTop ℝ≥0) : WithTop ℝ≥0 := τ.map (dy k)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma isStoppingTime_dyT {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) : IsStoppingTime ℱ (fun ω => dyT k (τ ω)) := by
  intro t
  have : {ω | dyT k (τ ω) ≤ (t : WithTop ℝ≥0)} = {ω | τ ω ≤ (fl k t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dyT]
    cases τ ω with
    | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
    | coe x =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      exact dy_le_iff k x t
  rw [this]
  exact ℱ.mono (fl_le k t) _ (hτ (fl k t))

lemma countable_range_dyT (k : ℕ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    (Set.range (fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0))).Countable := by
  have hS : (({(t : WithTop ℝ≥0)} : Set (WithTop ℝ≥0)) ∪
      Set.range (fun j : ℕ => (((j : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0))).Countable :=
    (Set.countable_singleton _).union (Set.countable_range _)
  refine hS.mono ?_
  rintro _ ⟨ω, rfl⟩
  simp only [dyT]
  cases τ ω with
  | top => left; simp only [WithTop.map_top, Set.mem_singleton_iff]; exact min_eq_right le_top
  | coe x =>
    simp only [WithTop.map_coe]
    rcases le_total (dy k x) t with h | h
    · right
      refine ⟨⌈(x : ℝ) * 2 ^ k⌉₊, ?_⟩
      rw [min_eq_left (by exact_mod_cast h)]
      rfl
    · left
      rw [min_eq_right (by exact_mod_cast h)]
      rfl


lemma untopA_eq_iff_of_le {a : WithTop ℝ≥0} {t i : ℝ≥0} (ha : a ≤ t) :
    a.untopA = i ↔ a = (i : WithTop ℝ≥0) := by
  cases a with
  | top => exact absurd ha (by simp only [top_le_iff, WithTop.coe_ne_top, not_false_eq_true])
  | coe x => exact ⟨fun h => by rw [← h]; rfl, fun h => by
      rw [WithTop.coe_eq_coe.1 h]; rfl⟩

lemma measurable_comp_countable {β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    (g : ℝ≥0 → Ω → β) (σ : Ω → ℝ≥0) (hcount : (Set.range σ).Countable)
    (hσ : ∀ i, MeasurableSet[m] {ω | σ ω = i}) (hg : ∀ i ∈ Set.range σ, Measurable[m] (g i)) :
    Measurable[m] (fun ω => g (σ ω) ω) := by
  intro S hS
  have : (fun ω => g (σ ω) ω) ⁻¹' S = ⋃ i ∈ Set.range σ, {ω | σ ω = i} ∩ (g i) ⁻¹' S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro h; exact ⟨σ ω, ⟨ω, rfl⟩, rfl, h⟩
    · rintro ⟨i, _, h1, h2⟩; rw [h1]; exact h2
  rw [this]
  exact MeasurableSet.biUnion hcount fun i hi => (hσ i).inter (hg i hi hS)

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}

lemma integral_stoppedValue_eq {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {n : ℝ≥0}
    (hle : ∀ ω, ρ ω ≤ n) (hc : (Set.range ρ).Countable) :
    Integrable (stoppedValue N ρ) P ∧ ∫ ω, stoppedValue N ρ ω ∂P = ∫ ω, N n ω ∂P := by
  have h := hN.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hρ hle hc
  exact ⟨integrable_condExp.congr h.symm, by
    rw [integral_congr_ae h, integral_condExp (hρ.measurableSpace_le_of_le hle)]⟩

/-- the approximating stopped processes -/
noncomputable def Sk (N : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess N (fun ω => dyT k (τ ω)) t ω

lemma Sk_eq_stoppedValue (N : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    Sk N τ k t = stoppedValue N (fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0)) := by
  funext ω
  simp only [Sk, stoppedProcess, stoppedValue, min_comm]

lemma Sk_setIntegral_eq {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (k : ℕ) {u v : ℝ≥0} (huv : u ≤ v)
    {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
    ∫ ω in A, Sk N τ k v ω ∂P = ∫ ω in A, Sk N τ k u ω ∂P := by
  classical
  set σ : Ω → WithTop ℝ≥0 := fun ω => dyT k (τ ω) with hσ_def
  have hσ : IsStoppingTime ℱ σ := isStoppingTime_dyT hτ k
  set ρv : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (v : WithTop ℝ≥0)
  set ρu : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (u : WithTop ℝ≥0)
  have hρv : IsStoppingTime ℱ ρv := hσ.min_const v
  have hρu : IsStoppingTime ℱ ρu := hσ.min_const u
  set ρ : Ω → WithTop ℝ≥0 := A.piecewise ρv ρu with hρ_def
  have hρ : IsStoppingTime ℱ ρ := by
    intro t
    by_cases htu : u ≤ t
    · have : {ω | ρ ω ≤ (t : WithTop ℝ≥0)} =
          (A ∩ {ω | ρv ω ≤ t}) ∪ (Aᶜ ∩ {ω | ρu ω ≤ t}) := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [hρ_def, Set.piecewise, hω]
      rw [this]
      exact ((ℱ.mono htu _ hA).inter (hρv t)).union ((ℱ.mono htu _ hA).compl.inter (hρu t))
    · push Not at htu
      have : {ω | ρ ω ≤ (t : WithTop ℝ≥0)} = {ω | σ ω ≤ t} := by
        ext ω
        have h1 : ¬ ((v : WithTop ℝ≥0) ≤ t) := by
          exact_mod_cast (not_le.2 (lt_of_lt_of_le htu huv))
        have h2 : ¬ ((u : WithTop ℝ≥0) ≤ t) := by exact_mod_cast (not_le.2 htu)
        by_cases hω : ω ∈ A
        · simp only [hρ_def, Set.piecewise, hω, if_true, Set.mem_ofPred_eq, ρv, min_le_iff, h1,
            or_false]
        · simp only [hρ_def, Set.piecewise, hω, if_false, Set.mem_ofPred_eq, ρu, min_le_iff, h2,
            or_false]
      rw [this]
      exact hσ t
  have hcv : (Set.range ρv).Countable := countable_range_dyT k τ v
  have hcu : (Set.range ρu).Countable := countable_range_dyT k τ u
  have hc : (Set.range ρ).Countable := by
    refine (hcv.union hcu).mono ?_
    rintro _ ⟨ω, rfl⟩
    by_cases hω : ω ∈ A
    · left; exact ⟨ω, by simp [hρ_def, Set.piecewise, hω]⟩
    · right; exact ⟨ω, by simp [hρ_def, Set.piecewise, hω]⟩
  have hρv_le : ∀ ω, ρv ω ≤ v := fun ω => min_le_right _ _
  have hρu_le : ∀ ω, ρu ω ≤ v := fun ω => (min_le_right _ _).trans (by exact_mod_cast huv)
  have hρ_le : ∀ ω, ρ ω ≤ v := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [hρ_def, Set.piecewise, hω, if_true]; exact hρv_le ω
    · simp only [hρ_def, Set.piecewise, hω, if_false]; exact hρu_le ω
  obtain ⟨hiρ, hEρ⟩ := integral_stoppedValue_eq hN hρ hρ_le hc
  obtain ⟨hiv, hEv⟩ := integral_stoppedValue_eq hN hρv hρv_le hcv
  obtain ⟨hiu, hEu⟩ := integral_stoppedValue_eq hN hρu hρu_le hcu
  have hAm : MeasurableSet A := ℱ.le u _ hA
  have hpw : stoppedValue N ρ = A.piecewise (stoppedValue N ρv) (stoppedValue N ρu) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [stoppedValue, hρ_def, Set.piecewise, hω]
  rw [hpw, integral_piecewise hAm hiv.integrableOn hiu.integrableOn] at hEρ
  have hsplit := integral_add_compl hAm hiu
  rw [Sk_eq_stoppedValue, Sk_eq_stoppedValue]
  linarith

lemma Sk_tendsto {N : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun k => Sk N τ k t ω) atTop (𝓝 (stoppedProcess N τ t ω)) := by
  cases h : τ ω with
  | top =>
    have : ∀ k, Sk N τ k t ω = stoppedProcess N τ t ω := by
      intro k
      simp only [Sk, stoppedProcess, dyT, h, WithTop.map_top]
    simp only [this]
    exact tendsto_const_nhds
  | coe x =>
    have e1 : ∀ k, Sk N τ k t ω = N (min t (dy k x)) ω := by
      intro k
      simp only [Sk, stoppedProcess, dyT, h, WithTop.map_coe]
      rw [← WithTop.coe_min]; rfl
    have e2 : stoppedProcess N τ t ω = N (min t x) ω := by
      simp only [stoppedProcess, h]
      rw [← WithTop.coe_min]; rfl
    simp only [e1, e2]
    have hm : Tendsto (fun k => min t (dy k x)) atTop (𝓝[Set.Ici (min t x)] (min t x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
        (min_le_min_left t (le_dy k x) : min t x ≤ min t (dy k x))⟩
      exact ((continuous_const.min continuous_id).tendsto x).comp
        ((dy_tendsto x).mono_right nhdsWithin_le_nhds)
    exact (hrc ω (min t x)).tendsto.comp hm

lemma Sk_measurable {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (k : ℕ) (t : ℝ≥0) :
    Measurable[ℱ t] (Sk N τ k t) := by
  set ρ : Ω → WithTop ℝ≥0 := fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0)
  have hρ : IsStoppingTime ℱ ρ := (isStoppingTime_dyT hτ k).min_const t
  have hc : (Set.range ρ).Countable := countable_range_dyT k τ t
  have hρle : ∀ ω, ρ ω ≤ t := fun ω => min_le_right _ _
  rw [Sk_eq_stoppedValue]
  refine measurable_comp_countable N (fun ω => (ρ ω).untopA)
    (hc.image _ |>.mono (by rintro _ ⟨ω, rfl⟩; exact ⟨ρ ω, ⟨ω, rfl⟩, rfl⟩)) (fun i => ?_)
    (fun i hi => ?_)
  · by_cases hit : i ≤ t
    · have : {ω | (ρ ω).untopA = i} = {ω | ρ ω = (i : WithTop ℝ≥0)} := by
        ext ω; exact untopA_eq_iff_of_le (hρle ω)
      rw [this]
      exact ℱ.mono hit _ (hρ.measurableSet_eq_of_countable_range hc i)
    · have : {ω | (ρ ω).untopA = i} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        rw [untopA_eq_iff_of_le (hρle ω)] at h
        have := hρle ω
        rw [h] at this
        exact hit (by exact_mod_cast this)
      rw [this]; exact @MeasurableSet.empty _ (ℱ t)
  · obtain ⟨ω, rfl⟩ := hi
    have hle : (ρ ω).untopA ≤ t := by
      have h1 := hρle ω
      cases h : ρ ω with
      | top => rw [h] at h1; exact absurd h1 (by simp only [top_le_iff, WithTop.coe_ne_top,
          not_false_eq_true])
      | coe x => rw [h] at h1; exact_mod_cast h1
    exact ((hN.1 _).measurable).mono (ℱ.mono hle) le_rfl

end EthierKurtz.OSTaux

open EthierKurtz.OSTaux in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℝ) (hN : Martingale N ℱ P)
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess N τ) ℱ P := by
  -- uniform integrability and L¹ convergence at each time
  have key : ∀ t : ℝ≥0, Integrable (stoppedProcess N τ t) P ∧
      Tendsto (fun k => eLpNorm (Sk N τ k t - stoppedProcess N τ t) 1 P) atTop (𝓝 0) := by
    intro t
    set ρ : ℕ → Ω → WithTop ℝ≥0 := fun k ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0)
    have hρ : ∀ k, IsStoppingTime ℱ (ρ k) := fun k => (isStoppingTime_dyT hτ k).min_const t
    have hρle : ∀ k ω, ρ k ω ≤ t := fun k ω => min_le_right _ _
    have hae : ∀ k, Sk N τ k t =ᵐ[P] P[N t | (hρ k).measurableSpace] := by
      intro k
      rw [Sk_eq_stoppedValue]
      exact hN.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hρ k) (hρle k)
        (countable_range_dyT k τ t)
    have hUI0 := (hN.integrable t).uniformIntegrable_condExp
      (fun k => (hρ k).measurableSpace_le_of_le (hρle k))
    have hUI : UniformIntegrable (fun k => Sk N τ k t) 1 P :=
      hUI0.ae_eq (fun k => (hae k).symm)
    have htends : ∀ᵐ ω ∂P, Tendsto (fun k => Sk N τ k t ω) atTop
        (𝓝 (stoppedProcess N τ t ω)) := Eventually.of_forall (Sk_tendsto hrc τ t)
    have hmem : MemLp (stoppedProcess N τ t) 1 P := hUI.memLp_of_ae_tendsto htends
    refine ⟨memLp_one_iff_integrable.1 hmem, ?_⟩
    exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun k => ((Sk_measurable hN hτ k t).mono (ℱ.le t) le_rfl).aestronglyMeasurable)
      hmem hUI.2.1 htends
  have hadapt : ∀ t, StronglyMeasurable[ℱ t] (stoppedProcess N τ t) := by
    intro t
    refine stronglyMeasurable_of_tendsto (u := atTop)
      (fun k => (Sk_measurable hN hτ k t).stronglyMeasurable) ?_
    exact tendsto_pi_nhds.2 (Sk_tendsto hrc τ t)
  refine ⟨hadapt, fun u v huv => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) (key v).1
    (fun s _ _ => (key u).1.integrableOn) (fun s hs _ => ?_)
    ((hadapt u).aestronglyMeasurable)).symm
  have hlim : ∀ t, Tendsto (fun k => ∫ ω in s, Sk N τ k t ω ∂P) atTop
      (𝓝 (∫ ω in s, stoppedProcess N τ t ω ∂P)) := by
    intro t
    refine tendsto_setIntegral_of_L1' _ (key t).1.aestronglyMeasurable
      (Eventually.of_forall fun k => ?_) (key t).2 s
    rw [Sk_eq_stoppedValue]
    exact (integral_stoppedValue_eq hN ((isStoppingTime_dyT hτ k).min_const t)
      (fun ω => min_le_right _ _) (countable_range_dyT k τ t)).1
  have heq : ∀ k, ∫ ω in s, Sk N τ k v ω ∂P = ∫ ω in s, Sk N τ k u ω ∂P :=
    fun k => Sk_setIntegral_eq hN hτ k huv hs
  have := tendsto_nhds_unique ((hlim v).congr heq) (hlim u)
  exact this.symm
