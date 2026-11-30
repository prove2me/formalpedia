-- Prove2me | solution 1 for FoundationsML.MultiClass.conditional_error_uniform_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:42.102894+00:00
-- url     : https://prove2.me/submissions/2a293be6-031c-4a93-aebf-f742ba6987a2

import Mathlib

open MeasureTheory ProbabilityTheory Finset

namespace MMGL4Aux

lemma hoeff_on {𝒵 : Type*} [MeasurableSpace 𝒵] (D : Measure 𝒵) [IsProbabilityMeasure D]
    (A E : Set 𝒵) (hA : MeasurableSet A) (hE : MeasurableSet E) (t : ℝ) :
    ∫ z in A, Real.exp (t * (D.real (A ∩ E) / D.real A - E.indicator (fun _ => (1 : ℝ)) z) -
      t ^ 2 / 8) ∂D ≤ D.real A := by
  by_cases h0 : D A = 0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]; exact measureReal_nonneg
  set ν := D[|A] with hν
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
  have hDA : 0 < D.real A := by
    rw [measureReal_def]; exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
  set ε := D.real (A ∩ E) / D.real A with hε
  set X : 𝒵 → ℝ := fun z => -(E.indicator (fun _ => (1 : ℝ)) z) with hX
  have hXm : Measurable X := (measurable_const.indicator hE).neg
  have hXI : ∀ z, X z ∈ Set.Icc (-1 : ℝ) 0 := by
    intro z; simp only [hX, Set.mem_Icc]
    by_cases h : z ∈ E <;> simp [Set.indicator, h]
  have hEX : ∫ z, X z ∂ν = -ε := by
    simp only [hX]
    have hi : ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂ν = ν.real E := integral_indicator_one hE
    rw [integral_neg, hi, hε, measureReal_def, cond_apply hA,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    ring
  have hS := hasSubgaussianMGF_of_mem_Icc (μ := ν) hXm.aemeasurable (ae_of_all _ hXI)
  have hmgf := hS.mgf_le t
  have hc : (((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    push_cast; norm_num
  rw [hc] at hmgf
  -- the integral against `ν`
  have hmgf' : ∫ z, Real.exp (t * (ε - E.indicator (fun _ => (1 : ℝ)) z)) ∂ν ≤
      Real.exp (t ^ 2 / 8) := by
    have e : ∀ z, t * (X z - ∫ z, X z ∂ν) = t * (ε - E.indicator (fun _ => (1 : ℝ)) z) := by
      intro z; rw [hEX]; simp only [hX]; ring
    unfold mgf at hmgf
    simp only [e] at hmgf
    convert hmgf using 2; ring
  -- transfer to the restricted measure
  have htr : ∀ f : 𝒵 → ℝ, ∫ z in A, f z ∂D = D.real A * ∫ z, f z ∂ν := by
    intro f
    rw [hν, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hDA.ne', one_mul]
  rw [htr]
  have : ∫ z, Real.exp (t * (ε - E.indicator (fun _ => (1 : ℝ)) z) - t ^ 2 / 8) ∂ν ≤ 1 := by
    have e : ∀ z, Real.exp (t * (ε - E.indicator (fun _ => (1 : ℝ)) z) - t ^ 2 / 8) =
        Real.exp (-(t ^ 2 / 8)) * Real.exp (t * (ε - E.indicator (fun _ => (1 : ℝ)) z)) := by
      intro z; rw [← Real.exp_add]; ring_nf
    simp only [e]
    rw [integral_const_mul]
    calc Real.exp (-(t ^ 2 / 8)) * ∫ z, Real.exp (t * (ε - E.indicator (fun _ => (1 : ℝ)) z)) ∂ν
        ≤ Real.exp (-(t ^ 2 / 8)) * Real.exp (t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hmgf' (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith


lemma count_expansion {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) (n : ℕ) :
    (if ∑ i, a i = n then (1 : ℝ) else 0) =
      ∑ I ∈ powersetCard n (univ : Finset (Fin m)),
        ∏ i, (if i ∈ I then a i else 1 - a i) := by
  classical
  set s := univ.filter (fun i => a i = 1) with hs
  have hprod : ∀ I : Finset (Fin m), ∏ i, (if i ∈ I then a i else 1 - a i) =
      if I = s then 1 else 0 := by
    intro I
    by_cases hI : I = s
    · rw [if_pos hI]
      refine prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [if_pos hi]; rw [hI, hs, mem_filter] at hi; exact hi.2
      · rw [if_neg hi]
        rw [hI, hs, mem_filter] at hi
        rcases ha i with h | h
        · rw [h]; ring
        · exact absurd ⟨mem_univ _, h⟩ hi
    · rw [if_neg hI]
      -- some coordinate disagrees
      have : ∃ i, (i ∈ I ∧ a i = 0) ∨ (i ∉ I ∧ a i = 1) := by
        by_contra hcon
        push Not at hcon
        apply hI
        ext i
        simp only [hs, mem_filter, mem_univ, true_and]
        constructor
        · intro hi
          rcases ha i with h | h
          · exact absurd h ((hcon i).1 hi)
          · exact h
        · intro h
          by_contra hi
          exact (hcon i).2 hi h
      obtain ⟨i, hi⟩ := this
      refine prod_eq_zero (mem_univ i) ?_
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, h2]
      · rw [if_neg h1, h2]; ring
  simp_rw [hprod]
  rw [sum_ite_eq']
  have hsum : ∑ i, a i = (s.card : ℝ) := by
    rw [hs, card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rcases ha i with h | h <;> simp [h]
  rw [hsum]
  have : s ∈ powersetCard n univ ↔ (s.card : ℝ) = n := by
    rw [mem_powersetCard]; simp
  by_cases h : (s.card : ℝ) = n
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]



lemma int_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact h ω)

lemma per_n {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (Z : Fin m → Ω → 𝒵) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (D : Measure 𝒵) [IsProbabilityMeasure D] (hD : ∀ i, P.map (Z i) = D)
    (A E : Set 𝒵) (hA : MeasurableSet A) (hE : MeasurableSet E) (c : ℝ) (hc : 0 ≤ c)
    (n : ℕ) (hn : 1 ≤ n) :
    P.real {ω | ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) = n ∧
        Real.sqrt (c * n / 2) < ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) *
          (D.real (A ∩ E) / D.real A - E.indicator (fun _ => (1 : ℝ)) (Z i ω))} ≤
      Real.exp (-c) * P.real {ω | ∑ i, A.indicator (fun _ => (1 : ℝ)) (Z i ω) = n} := by
  set a : 𝒵 → ℝ := A.indicator (fun _ => (1 : ℝ)) with ha
  set e : 𝒵 → ℝ := E.indicator (fun _ => (1 : ℝ)) with he
  set ε := D.real (A ∩ E) / D.real A with hε
  have ham : Measurable a := measurable_const.indicator hA
  have hem : Measurable e := measurable_const.indicator hE
  have ha01 : ∀ z, a z = 0 ∨ a z = 1 := fun z => by
    by_cases h : z ∈ A <;> simp [ha, Set.indicator, h]
  have he01 : ∀ z, e z = 0 ∨ e z = 1 := fun z => by
    by_cases h : z ∈ E <;> simp [he, Set.indicator, h]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s0 := Real.sqrt (c * n / 2) with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs0sq : s0 ^ 2 = c * n / 2 := Real.sq_sqrt (by positivity)
  set t := 4 * s0 / n with ht
  have ht0 : 0 ≤ t := by positivity
  set g : 𝒵 → ℝ := fun z => Real.exp (a z * (t * (ε - e z) - t ^ 2 / 8)) with hg
  have hgm : Measurable g := by
    simp only [hg]; fun_prop
  set Bg := Real.exp (t * (|ε| + 1)) with hBg
  have hg0 : ∀ z, 0 < g z := fun z => Real.exp_pos _
  have hgB : ∀ z, g z ≤ Bg := by
    intro z
    simp only [hg, hBg]
    apply Real.exp_le_exp.2
    rcases ha01 z with h | h
    · rw [h, zero_mul]; positivity
    · rw [h, one_mul]
      have : t * (ε - e z) ≤ t * (|ε| + 1) := by
        apply mul_le_mul_of_nonneg_left _ ht0
        rcases he01 z with h' | h' <;> rw [h'] <;> linarith [le_abs_self ε, neg_abs_le ε]
      nlinarith [sq_nonneg t]
  have hB1 : 1 ≤ Bg := Real.one_le_exp (by positivity)
  -- the composite random variables
  have hcomp : ∀ i (f : 𝒵 → ℝ), Measurable f → ∫ ω, f (Z i ω) ∂P = ∫ z, f z ∂D := by
    intro i f hf
    rw [← hD i, integral_map (hZ i).aemeasurable hf.aestronglyMeasurable]
  -- h-functions
  set hI : Finset (Fin m) → Fin m → 𝒵 → ℝ := fun I i z => if i ∈ I then a z else 1 - a z with hhI
  have hIm : ∀ I i, Measurable (hI I i) := by
    intro I i; simp only [hhI]; split_ifs
    · exact ham
    · exact measurable_const.sub ham
  have hI01 : ∀ I i z, 0 ≤ hI I i z ∧ hI I i z ≤ 1 := by
    intro I i z; simp only [hhI]
    rcases ha01 z with h | h <;> split_ifs <;> simp [h]
  -- termwise comparison
  have hterm : ∀ I i, ∫ ω, hI I i (Z i ω) * g (Z i ω) ∂P ≤ ∫ ω, hI I i (Z i ω) ∂P := by
    intro I i
    rw [hcomp i (fun z => hI I i z * g z) ((hIm I i).mul hgm), hcomp i _ (hIm I i)]
    by_cases hiI : i ∈ I
    · have e1 : (fun z => hI I i z * g z) =
          A.indicator (fun z => Real.exp (t * (ε - e z) - t ^ 2 / 8)) := by
        funext z
        simp only [hhI, if_pos hiI, hg, ha]
        by_cases hz : z ∈ A <;> simp [Set.indicator, hz]
      have e2 : (fun z => hI I i z) = a := by funext z; simp only [hhI, if_pos hiI]
      rw [e1, e2, integral_indicator hA, ha]
      calc _ ≤ D.real A := hoeff_on D A E hA hE t
        _ = _ := (integral_indicator_one hA).symm
    · have e1 : (fun z => hI I i z * g z) = fun z => hI I i z := by
        funext z
        simp only [hhI, if_neg hiI, hg]
        rcases ha01 z with h | h <;> simp [h]
      rw [e1]
  -- the indicator of `N = n` and the main function
  set N : Ω → ℝ := fun ω => ∑ i, a (Z i ω) with hN
  have hNm : Measurable N := Finset.measurable_sum _ fun i _ => ham.comp (hZ i)
  set Y : Ω → ℝ := fun ω => ∑ i, a (Z i ω) * (ε - e (Z i ω)) with hY
  have hYm : Measurable Y := Finset.measurable_sum _ fun i _ =>
    (ham.comp (hZ i)).mul (measurable_const.sub (hem.comp (hZ i)))
  set F : Ω → ℝ := fun ω => (if N ω = n then (1 : ℝ) else 0) * ∏ i, g (Z i ω) with hF
  have hexpand : ∀ ω, F ω = ∑ I ∈ powersetCard n (univ : Finset (Fin m)),
      ∏ i, hI I i (Z i ω) * g (Z i ω) := by
    intro ω
    simp only [hF, hN]
    rw [count_expansion (fun i => a (Z i ω)) (fun i => ha01 _) n, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    rw [← prod_mul_distrib]
  -- integrability
  have hprodm : ∀ I, Measurable (fun ω => ∏ i, hI I i (Z i ω) * g (Z i ω)) := fun I =>
    Finset.measurable_prod _ fun i _ => ((hIm I i).comp (hZ i)).mul (hgm.comp (hZ i))
  have hprodB : ∀ I ω, |∏ i, hI I i (Z i ω) * g (Z i ω)| ≤ Bg ^ m := by
    intro I ω
    rw [abs_of_nonneg (prod_nonneg fun i _ => mul_nonneg (hI01 I i _).1 (hg0 _).le)]
    calc ∏ i, hI I i (Z i ω) * g (Z i ω) ≤ ∏ _i : Fin m, Bg :=
          prod_le_prod (fun i _ => mul_nonneg (hI01 I i _).1 (hg0 _).le) fun i _ => by
            nlinarith [(hI01 I i (Z i ω)).1, (hI01 I i (Z i ω)).2, hgB (Z i ω), hg0 (Z i ω)]
      _ = Bg ^ m := by rw [prod_const, card_univ, Fintype.card_fin]
  have hprodI : ∀ I, Integrable (fun ω => ∏ i, hI I i (Z i ω) * g (Z i ω)) P := fun I =>
    int_of_abs_le P _ (hprodm I) _ (hprodB I)
  have hFI : Integrable F P := by
    have : F = fun ω => ∑ I ∈ powersetCard n (univ : Finset (Fin m)),
        ∏ i, hI I i (Z i ω) * g (Z i ω) := funext hexpand
    rw [this]; exact integrable_finset_sum _ fun I _ => hprodI I
  -- integral of F
  have hintF : ∫ ω, F ω ∂P ≤ P.real {ω | N ω = n} := by
    rw [integral_congr_ae (ae_of_all _ hexpand), integral_finset_sum _ fun I _ => hprodI I]
    have hk : ∀ I, ∫ ω, ∏ i, hI I i (Z i ω) * g (Z i ω) ∂P ≤ ∫ ω, ∏ i, hI I i (Z i ω) ∂P := by
      intro I
      rw [hind.integral_fun_prod_comp (f := fun i z => hI I i z * g z)
          (fun i => (hZ i).aemeasurable)
          (fun i => ((hIm I i).mul hgm).aestronglyMeasurable),
        hind.integral_fun_prod_comp (f := fun i z => hI I i z) (fun i => (hZ i).aemeasurable)
          (fun i => (hIm I i).aestronglyMeasurable)]
      exact prod_le_prod (fun i _ => integral_nonneg fun ω =>
        mul_nonneg (hI01 I i _).1 (hg0 _).le) fun i _ => hterm I i
    calc ∑ I ∈ powersetCard n univ, ∫ ω, ∏ i, hI I i (Z i ω) * g (Z i ω) ∂P
        ≤ ∑ I ∈ powersetCard n univ, ∫ ω, ∏ i, hI I i (Z i ω) ∂P := sum_le_sum fun I _ => hk I
      _ = ∫ ω, ∑ I ∈ powersetCard n (univ : Finset (Fin m)), ∏ i, hI I i (Z i ω) ∂P := by
          rw [integral_finset_sum]
          intro I _
          refine int_of_abs_le P _ (Finset.measurable_prod _ fun i _ => (hIm I i).comp (hZ i)) 1
            fun ω => ?_
          rw [abs_of_nonneg (prod_nonneg fun i _ => (hI01 I i _).1)]
          exact prod_le_one (fun i _ => (hI01 I i _).1) fun i _ => (hI01 I i _).2
      _ = ∫ ω, {ω | N ω = n}.indicator (fun _ => (1 : ℝ)) ω ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [hhI]
          rw [← count_expansion (fun i => a (Z i ω)) (fun i => ha01 _) n]
          simp only [Set.indicator, Set.mem_setOf_eq, hN]
      _ = P.real {ω | N ω = n} :=
          integral_indicator_one (hNm (measurableSet_singleton _))
  -- pointwise domination
  have hset_m : MeasurableSet {ω | N ω = n ∧ s0 < Y ω} :=
    (hNm (measurableSet_singleton _)).inter (measurableSet_lt measurable_const hYm)
  have hdom : ∀ ω, {ω | N ω = n ∧ s0 < Y ω}.indicator (fun _ => (1 : ℝ)) ω ≤
      Real.exp (-c) * F ω := by
    intro ω
    by_cases hω : ω ∈ {ω | N ω = n ∧ s0 < Y ω}
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hNn, hYs⟩ := hω
      simp only [hF, if_pos hNn, one_mul, hg]
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.one_le_exp
      have hsum : ∑ i, a (Z i ω) * (t * (ε - e (Z i ω)) - t ^ 2 / 8) = t * Y ω - t ^ 2 / 8 * N ω := by
        simp only [hY, hN, mul_sum]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by ring
      rw [hsum, hNn]
      have h1 : t * s0 = 2 * c := by
        rw [ht]; field_simp; rw [pow_two] at hs0sq; nlinarith [hs0sq]
      have h2 : t ^ 2 / 8 * n = c := by
        rw [ht]; field_simp; nlinarith [hs0sq]
      have h3 : t * s0 ≤ t * Y ω := mul_le_mul_of_nonneg_left hYs.le ht0
      linarith
    · rw [Set.indicator_of_notMem hω]
      have : 0 ≤ F ω := mul_nonneg (by split_ifs <;> norm_num)
        (prod_nonneg fun i _ => (hg0 _).le)
      positivity
  calc P.real {ω | N ω = n ∧ s0 < Y ω}
      = ∫ ω, {ω | N ω = n ∧ s0 < Y ω}.indicator (fun _ => (1 : ℝ)) ω ∂P :=
        (integral_indicator_one hset_m).symm
    _ ≤ ∫ ω, Real.exp (-c) * F ω ∂P := by
        refine integral_mono ?_ (hFI.const_mul _) hdom
        exact (integrable_const 1).indicator hset_m
    _ = Real.exp (-c) * ∫ ω, F ω ∂P := integral_const_mul _ _
    _ ≤ Real.exp (-c) * P.real {ω | N ω = n} :=
        mul_le_mul_of_nonneg_left hintF (Real.exp_pos _).le



end MMGL4Aux

open MMGL4Aux

theorem solution {Ω 𝒵 𝒜 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒜]
    [Countable 𝒯] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵) [IsProbabilityMeasure D]
    (hD : ∀ i, P.map (Z i) = D)
    (pred : 𝒜 → Set 𝒵) (hpred : ∀ A, MeasurableSet (pred A)) (lenA : 𝒜 → ℕ)
    (hksA : Summable (fun A => (2 : ℝ) ^ (-(lenA A : ℝ))))
    (hkA : ∑' A, (2 : ℝ) ^ (-(lenA A : ℝ)) ≤ 1)
    (err : 𝒯 → Set 𝒵) (herr : ∀ T, MeasurableSet (err T)) (lenT : 𝒯 → ℕ)
    (hksT : Summable (fun T => (2 : ℝ) ^ (-(lenT T : ℝ))))
    (hkT : ∑' T, (2 : ℝ) ^ (-(lenT T : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `|S_A| = ∑ᵢ 1[Zᵢ ∈ A]`, `ε̂_A(T) = |{i : Zᵢ ∈ A ∩ err T}| / |S_A|`,
    -- `ε_A(T) = D(A ∩ err T) / D(A)`
    P {ω | ∃ A T, 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)} ≤ ENNReal.ofReal δ := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  -- per pair bound
  have hAT : ∀ A T, P {ω | 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)} ≤
      ENNReal.ofReal (δ * (2 : ℝ) ^ (-(lenA A : ℝ)) * (2 : ℝ) ^ (-(lenT T : ℝ))) := by
    intro A T
    classical
    set a : 𝒵 → ℝ := (pred A).indicator (fun _ => (1 : ℝ)) with ha
    set e : 𝒵 → ℝ := (err T).indicator (fun _ => (1 : ℝ)) with he
    have ham : Measurable a := measurable_const.indicator (hpred A)
    set c := ((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) with hc
    have hc0 : 0 ≤ c := by positivity
    set ε := D.real (pred A ∩ err T) / D.real (pred A) with hε
    set N : Ω → ℝ := fun ω => ∑ i, a (Z i ω) with hN
    have hNm : Measurable N := Finset.measurable_sum _ fun i _ => ham.comp (hZ i)
    set Sn : ℕ → Set Ω := fun n => {ω | N ω = n ∧ Real.sqrt (c * n / 2) <
        ∑ i, a (Z i ω) * (ε - e (Z i ω))} with hSn
    -- `N` is a natural number
    have hNnat : ∀ ω, N ω = ((univ.filter fun i => Z i ω ∈ pred A).card : ℝ) := by
      intro ω
      simp only [hN, ha, Set.indicator]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have hsub : {ω | 0 < N ω ∧ (∑ i, a (Z i ω) * e (Z i ω)) / N ω +
        Real.sqrt (c / (2 * N ω)) < ε} ⊆ ⋃ n ∈ Finset.Icc 1 m, Sn n := by
      intro ω ⟨hN0, hω⟩
      set k := (univ.filter fun i => Z i ω ∈ pred A).card with hk
      have hNk : N ω = k := hNnat ω
      have hk1 : 1 ≤ k := by
        have : (0 : ℝ) < k := hNk ▸ hN0
        exact_mod_cast this
      have hkm : k ≤ m := by
        have := card_le_univ (univ.filter fun i => Z i ω ∈ pred A)
        simpa [hk] using this
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      refine ⟨k, ⟨hk1, hkm⟩, hNk, ?_⟩
      -- multiply the inequality by `N`
      have hY : ∑ i, a (Z i ω) * (ε - e (Z i ω)) = N ω * ε - ∑ i, a (Z i ω) * e (Z i ω) := by
        simp only [hN, mul_sub, sum_sub_distrib, sum_mul]
        try (refine congrArg₂ _ (sum_congr rfl fun i _ => by ring) rfl)
      have hsq : N ω * Real.sqrt (c / (2 * N ω)) = Real.sqrt (c * k / 2) := by
        have e1 : c * k / 2 = N ω ^ 2 * (c / (2 * N ω)) := by
          rw [hNk]; field_simp
        rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN0.le]
      have := mul_lt_mul_of_pos_left hω hN0
      rw [mul_add, mul_div_cancel₀ _ hN0.ne', hsq] at this
      rw [hY]; linarith
    have hSm : ∀ n, MeasurableSet (Sn n) := fun n =>
      (hNm (measurableSet_singleton _)).inter (measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun i _ => (ham.comp (hZ i)).mul
          (measurable_const.sub ((measurable_const.indicator (herr T)).comp (hZ i)))))
    have hper : ∀ n ∈ Finset.Icc 1 m, P.real (Sn n) ≤ Real.exp (-c) * P.real {ω | N ω = n} :=
      fun n hn => per_n P m Z hZ hind D hD (pred A) (err T) (hpred A) (herr T) c hc0 n
        (Finset.mem_Icc.1 hn).1
    have hdisj : (↑(Finset.Icc 1 m) : Set ℕ).PairwiseDisjoint (fun n => {ω | N ω = (n : ℝ)}) := by
      intro x _ y _ hxy
      refine Set.disjoint_left.2 fun ω h1 h2 => hxy ?_
      have : (x : ℝ) = y := (show N ω = x from h1).symm.trans (show N ω = y from h2)
      exact_mod_cast this
    have hsumN : ∑ n ∈ Finset.Icc 1 m, P.real {ω | N ω = n} ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj (fun n _ => hNm (measurableSet_singleton _))
        (fun n _ => measure_ne_top _ _)]
      exact measureReal_le_one
    have hexpc : Real.exp (-c) = δ * (2 : ℝ) ^ (-(lenA A : ℝ)) * (2 : ℝ) ^ (-(lenT T : ℝ)) := by
      have e1 : Real.exp (-Real.log (1 / δ)) = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      calc Real.exp (-c) = Real.exp (-Real.log (1 / δ)) * Real.exp (Real.log 2 * -(lenA A : ℝ)) *
            Real.exp (Real.log 2 * -(lenT T : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hc]; ring
        _ = _ := by
            rw [e1, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq : {ω | 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)} =
        {ω | 0 < N ω ∧ (∑ i, a (Z i ω) * e (Z i ω)) / N ω + Real.sqrt (c / (2 * N ω)) < ε} := rfl
    rw [heq]
    calc _ ≤ P (⋃ n ∈ Finset.Icc 1 m, Sn n) := measure_mono hsub
      _ = ENNReal.ofReal (P.real (⋃ n ∈ Finset.Icc 1 m, Sn n)) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (∑ n ∈ Finset.Icc 1 m, P.real (Sn n)) :=
          ENNReal.ofReal_le_ofReal (measureReal_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal (Real.exp (-c) * ∑ n ∈ Finset.Icc 1 m, P.real {ω | N ω = n}) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_sum]; exact sum_le_sum hper
      _ ≤ ENNReal.ofReal (Real.exp (-c)) := by
          apply ENNReal.ofReal_le_ofReal
          have := Real.exp_pos (-c)
          nlinarith
      _ = _ := by rw [hexpc]
  -- union over the two countable classes
  have hU : {ω | ∃ A T, 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)} =
      ⋃ A, ⋃ T, {ω | 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)} := by
    ext ω; simp
  rw [hU]
  set x : 𝒜 → ℝ := fun A => δ * (2 : ℝ) ^ (-(lenA A : ℝ)) with hx
  set y : 𝒯 → ℝ := fun T => (2 : ℝ) ^ (-(lenT T : ℝ)) with hy
  have hx0 : ∀ A, 0 ≤ x A := fun A => by positivity
  have hy0 : ∀ T, 0 ≤ y T := fun T => by positivity
  have hinner : ∀ A, ∑' T, ENNReal.ofReal (x A * y T) ≤ ENNReal.ofReal (x A) := by
    intro A
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun T => mul_nonneg (hx0 A) (hy0 T))
      (hksT.mul_left (x A))]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left]
    have := hx0 A
    nlinarith
  calc _ ≤ ∑' A, P (⋃ T, {ω | 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)}) := measure_iUnion_le _
    _ ≤ ∑' A, ∑' T, ENNReal.ofReal (x A * y T) := by
        refine ENNReal.tsum_le_tsum fun A => (measure_iUnion_le _).trans
          (ENNReal.tsum_le_tsum fun T => ?_)
        exact hAT A T
    _ ≤ ∑' A, ENNReal.ofReal (x A) := ENNReal.tsum_le_tsum hinner
    _ = ENNReal.ofReal (∑' A, x A) := (ENNReal.ofReal_tsum_of_nonneg hx0 (hksA.mul_left δ)).symm
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        simp only [hx]; rw [tsum_mul_left]
        nlinarith
