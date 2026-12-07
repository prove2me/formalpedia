-- Prove2me | solution 1 for DPVerify.honest_message_exists
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:43:58.347806+00:00
-- url     : https://prove2.me/submissions/734a4446-24e5-4093-8182-11bb6ddce918

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace DPAux

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Second-moment bound: for pairwise independent events `E_m` with `λ = ∑ Pr[E_m]`,
`Pr[no E_m occurs] ≤ 1/(λ+1)`. -/
lemma second_moment {M : Type} [Fintype M] [DecidableEq M] (E : M → Set Ω) (hE : ∀ m, MeasurableSet (E m))
    (hpair : ∀ m m', m ≠ m' → P.real (E m ∩ E m') = P.real (E m) * P.real (E m'))
    (lam : ℝ) (hlam : lam = ∑ m, P.real (E m)) (hl0 : 0 ≤ lam) :
    P.real (⋂ m, (E m)ᶜ) ≤ 1 / (lam + 1) := by
  set a := lam + 1 with ha_def
  have ha : 0 < a := by linarith
  set f : Ω → ℝ := fun ω => ∑ m, (E m).indicator (1 : Ω → ℝ) ω with hf
  have hA : MeasurableSet (⋂ m, (E m)ᶜ) := MeasurableSet.iInter fun m => (hE m).compl
  set g : Ω → ℝ := fun ω => 1 - (2 / a) * f ω +
    (1 / a ^ 2) * ∑ m, ∑ m', (E m ∩ E m').indicator (1 : Ω → ℝ) ω with hg
  have hpt : ∀ ω, (⋂ m, (E m)ᶜ).indicator (1 : Ω → ℝ) ω ≤ g ω := by
    intro ω
    have hfg : g ω = (1 - f ω / a) ^ 2 := by
      have : f ω ^ 2 = ∑ m, ∑ m', (E m ∩ E m').indicator (1 : Ω → ℝ) ω := by
        simp only [hf, sq, Finset.sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
      simp only [hg, ← this]
      field_simp
      ring
    rw [hfg]
    by_cases h : ω ∈ ⋂ m, (E m)ᶜ
    · have : f ω = 0 := by
        simp only [hf]
        refine Finset.sum_eq_zero fun m _ => ?_
        exact Set.indicator_of_notMem (Set.mem_iInter.1 h m) _
      simp [Set.indicator_of_mem h, this]
    · rw [Set.indicator_of_notMem h]; positivity
  have hint : ∀ s, MeasurableSet s → Integrable (s.indicator (1 : Ω → ℝ)) P :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  have hintf : Integrable f P := integrable_finsetSum _ fun m _ => hint _ (hE m)
  have hint2 : Integrable (fun ω => ∑ m, ∑ m', (E m ∩ E m').indicator (1 : Ω → ℝ) ω) P :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
      hint _ ((hE m).inter (hE m'))
  have hintg : Integrable g P :=
    ((integrable_const 1).sub (hintf.const_mul _)).add (hint2.const_mul _)
  have hIg : ∫ ω, g ω ∂P = 1 - (2 / a) * lam +
      (1 / a ^ 2) * ∑ m, ∑ m', P.real (E m ∩ E m') := by
    have hi1 : Integrable (fun ω => 1 - 2 / a * f ω) P := (integrable_const 1).sub (hintf.const_mul _)
    have hi2 : Integrable (fun ω => 1 / a ^ 2 * ∑ m, ∑ m', (E m ∩ E m').indicator (1 : Ω → ℝ) ω) P :=
      hint2.const_mul _
    have hi3 : Integrable (fun ω => 2 / a * f ω) P := hintf.const_mul _
    simp only [hg]
    rw [integral_add hi1 hi2, integral_sub (integrable_const 1) hi3, integral_const_mul,
      integral_const_mul, integral_const, hf,
      integral_finsetSum _ fun m _ => hint _ (hE m),
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
        hint _ ((hE m).inter (hE m'))]
    simp only [integral_indicator_one (hE _),
      integral_finsetSum _ fun m' _ => hint _ ((hE _).inter (hE m')),
      integral_indicator_one ((hE _).inter (hE _)), probReal_univ, smul_eq_mul, mul_one, hlam]
  have hS : ∑ m, ∑ m', P.real (E m ∩ E m') ≤ lam ^ 2 + lam := by
    have hterm : ∀ m m', P.real (E m ∩ E m') ≤
        P.real (E m) * P.real (E m') + if m = m' then P.real (E m) else 0 := by
      intro m m'
      by_cases h : m = m'
      · subst h
        rw [Set.inter_self, if_pos rfl]
        nlinarith [measureReal_nonneg (μ := P) (s := E m)]
      · rw [hpair m m' h, if_neg h, add_zero]
    calc ∑ m, ∑ m', P.real (E m ∩ E m')
        ≤ ∑ m, ∑ m', (P.real (E m) * P.real (E m') + if m = m' then P.real (E m) else 0) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => hterm m m'
      _ = lam ^ 2 + lam := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [← Finset.sum_mul_sum, hlam, sq]
  calc P.real (⋂ m, (E m)ᶜ) = ∫ ω, (⋂ m, (E m)ᶜ).indicator (1 : Ω → ℝ) ω ∂P :=
        (integral_indicator_one hA).symm
    _ ≤ ∫ ω, g ω ∂P := integral_mono (hint _ hA) hintg hpt
    _ ≤ 1 - (2 / a) * lam + (1 / a ^ 2) * (lam ^ 2 + lam) := by
        rw [hIg]; gcongr
    _ = 1 / (lam + 1) := by
        rw [ha_def]; field_simp; ring

/-- Lower bound on `Pr[U ≤ c]` for `U` uniform on the grid `{1/L, …, 1}`. -/
lemma grid_lower {L : ℕ} (hL : 0 < L) (U : Ω → ℝ) (hU : Measurable U)
    (hunif : ∀ k ∈ Finset.Icc 1 L, P (U ⁻¹' {(k : ℝ) / L}) = (L : ENNReal)⁻¹) (c : ℝ) :
    (((Finset.Icc 1 L).filter fun k : ℕ => (k : ℝ) / L ≤ c).card : ℝ) / L ≤
      P.real (U ⁻¹' Set.Iic c) := by
  set s := (Finset.Icc 1 L).filter fun k : ℕ => (k : ℝ) / L ≤ c with hs
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hsub : (⋃ k ∈ s, U ⁻¹' {(k : ℝ) / L}) ⊆ U ⁻¹' Set.Iic c := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop, hs,
      Finset.mem_filter] at hω
    obtain ⟨k, ⟨_, hk⟩, hω⟩ := hω
    show U ω ≤ c
    rw [hω]; exact hk
  have hdisj : (s : Set ℕ).PairwiseDisjoint (fun k => U ⁻¹' {(k : ℝ) / L}) := by
    intro k _ k' _ hkk'
    refine Set.disjoint_left.2 fun ω h1 h2 => hkk' ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    have : (k : ℝ) = k' := by
      field_simp at h2; exact h2
    exact_mod_cast this
  have hmeas := measure_biUnion_finset (μ := P) hdisj
    (fun k _ => hU (measurableSet_singleton _))
  have hval : P (⋃ k ∈ s, U ⁻¹' {(k : ℝ) / L}) = s.card * (L : ENNReal)⁻¹ := by
    rw [hmeas, Finset.sum_congr rfl fun k hk => hunif k (Finset.mem_filter.1 hk).1,
      Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) / L = P.real (⋃ k ∈ s, U ⁻¹' {(k : ℝ) / L}) := by
        rw [measureReal_def, hval, ENNReal.toReal_mul, ENNReal.toReal_inv]
        simp [div_eq_mul_inv]
    _ ≤ P.real (U ⁻¹' Set.Iic c) := measureReal_mono hsub

end DPAux

open DPAux in
theorem DPVerify_main {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : Type} [Fintype M] (L : ℕ) (hL : Fintype.card M ≤ L)
    (U : M → Ω → ℝ) (hU : ∀ m, Measurable (U m))
    (hunif : ∀ m, ∀ k ∈ Finset.Icc 1 L, P (U m ⁻¹' {(k : ℝ) / L}) = (L : ENNReal)⁻¹)
    (hpair : ∀ m m', m ≠ m' → IndepFun (U m) (U m') P)
    (μ : M → ℝ) (hμ0 : ∀ m, 0 ≤ μ m) (hμ1 : ∑ m, μ m = 1) (t : ℝ) (ht : 1 < t) :
    P {ω | ∀ m, t * μ m < U m ω} ≤ ENNReal.ofReal (1 / t) := by
  classical
  set E : M → Set Ω := fun m => U m ⁻¹' Set.Iic (t * μ m) with hEdef
  have hE : ∀ m, MeasurableSet (E m) := fun m => hU m measurableSet_Iic
  have hset : {ω | ∀ m, t * μ m < U m ω} = ⋂ m, (E m)ᶜ := by
    ext ω; simp [hEdef]
  have hMne : 0 < Fintype.card M := by
    rcases Nat.eq_zero_or_pos (Fintype.card M) with h | h
    · have : IsEmpty M := Fintype.card_eq_zero_iff.1 h
      simp at hμ1
    · exact h
  have hL0 : 0 < L := lt_of_lt_of_le hMne hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have ht0 : 0 < t := by linarith
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hbig : ∃ m, 1 ≤ t * μ m
  · obtain ⟨m, hm⟩ := hbig
    have hfull : ((Finset.Icc 1 L).filter fun k : ℕ => (k : ℝ) / L ≤ t * μ m) = Finset.Icc 1 L := by
      refine Finset.filter_true_of_mem fun k hk => ?_
      have hk' : (k : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.1 hk).2
      calc (k : ℝ) / L ≤ 1 := (div_le_one hLr).2 hk'
        _ ≤ t * μ m := hm
    have h1 := grid_lower P hL0 (U m) (hU m) (hunif m) (t * μ m)
    rw [hfull, Nat.card_Icc, Nat.add_sub_cancel, div_self hLr.ne'] at h1
    have h2 : P.real (E m)ᶜ = 0 := by
      rw [measureReal_compl (hE m), probReal_univ]
      linarith [measureReal_le_one (μ := P) (s := E m)]
    calc P.real (⋂ m, (E m)ᶜ) ≤ P.real (E m)ᶜ := measureReal_mono (Set.iInter_subset _ m)
      _ = 0 := h2
      _ ≤ 1 / t := by positivity
  · push Not at hbig
    have hlow : ∀ m, t * μ m - 1 / L ≤ P.real (E m) := by
      intro m
      have h1 := grid_lower P hL0 (U m) (hU m) (hunif m) (t * μ m)
      set c := t * μ m with hc
      have hc0 : 0 ≤ c := mul_nonneg ht0.le (hμ0 m)
      have hsub : Finset.Icc 1 ⌊c * L⌋₊ ⊆
          (Finset.Icc 1 L).filter fun k : ℕ => (k : ℝ) / L ≤ c := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
        have hkr : (k : ℝ) ≤ c * L := (Nat.le_floor_iff (by positivity)).1 hk2
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk1, ?_⟩, ?_⟩
        · have : (k : ℝ) < L := by nlinarith [hbig m]
          exact_mod_cast this.le
        · rw [div_le_iff₀ hLr]; exact hkr
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      have hfl : c * L - 1 ≤ (⌊c * L⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
      have : c - 1 / L ≤ (((Finset.Icc 1 L).filter fun k : ℕ => (k : ℝ) / L ≤ c).card : ℝ) / L := by
        rw [le_div_iff₀ hLr, sub_mul, one_div, inv_mul_cancel₀ hLr.ne']
        have : (⌊c * L⌋₊ : ℝ) ≤ (((Finset.Icc 1 L).filter fun k : ℕ => (k : ℝ) / L ≤ c).card : ℝ) := by
          exact_mod_cast hcard
        linarith
      linarith
    set lam := ∑ m, P.real (E m) with hlam
    have hlam1 : t - 1 ≤ lam := by
      have hs := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hlow m
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hμ1, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hs
      have : (Fintype.card M : ℝ) * (1 / L) ≤ 1 := by
        rw [mul_one_div, div_le_one hLr]; exact_mod_cast hL
      linarith
    have hpair' : ∀ m m', m ≠ m' → P.real (E m ∩ E m') = P.real (E m) * P.real (E m') := by
      intro m m' h
      rw [measureReal_def, measureReal_def, measureReal_def,
        (hpair m m' h).measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic,
        ENNReal.toReal_mul]
    have := second_moment P E hE hpair' lam hlam (by linarith)
    refine this.trans ?_
    exact one_div_le_one_div_of_le ht0 (by linarith)

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : Type} [Fintype M] (L : ℕ) (hL : Fintype.card M ≤ L)
    (U : M → Ω → ℝ) (hU : ∀ m, Measurable (U m))
    (hunif : ∀ m, ∀ k ∈ Finset.Icc 1 L, P (U m ⁻¹' {(k : ℝ) / L}) = (L : ENNReal)⁻¹)
    (hpair : ∀ m m', m ≠ m' → IndepFun (U m) (U m') P)
    (μ : M → ℝ) (hμ0 : ∀ m, 0 ≤ μ m) (hμ1 : ∑ m, μ m = 1) (t : ℝ) (ht : 1 < t) :
    P {ω | ∀ m, t * μ m < U m ω} ≤ ENNReal.ofReal (1 / t) :=
  DPVerify_main P L hL U hU hunif hpair μ hμ0 hμ1 t ht
