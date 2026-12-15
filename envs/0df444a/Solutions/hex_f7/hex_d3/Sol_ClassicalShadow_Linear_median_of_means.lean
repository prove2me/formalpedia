-- Prove2me | solution 1 for ClassicalShadow.Linear.median_of_means
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:58:48.000845+00:00
-- url     : https://prove2.me/submissions/7fd4346d-27a2-46ac-bb8d-f17df72f89ec

import Mathlib
import Definitions.hex_05.hex_a6.Def_ClassicalShadow_Linear_Setting

open Classical MeasureTheory ProbabilityTheory ClassicalShadow.Linear

theorem card_filter_eq_countP {K : ℕ} (x : Fin K → ℝ) (p : ℝ → Prop) [DecidablePred p] :
  (Finset.univ.filter (fun k => p (x k))).card = (List.ofFn x).countP (fun a => decide (p a)) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ← ih (fun i => x i.succ)]
    rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
    simp [add_comm]

theorem median_bad {K : ℕ} (x : Fin K → ℝ) (μ ε : ℝ) (hK : 1 ≤ K)
    (h : ε ≤ |median x - μ|) :
    K ≤ 2 * (Finset.univ.filter (fun k => ε ≤ |x k - μ|)).card := by
  set L := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b)) with hL
  have hperm : L.Perm (List.ofFn x) := List.mergeSort_perm _ _
  have hlen : L.length = K := by rw [hperm.length_eq]; simp
  have hsort : L.Pairwise (fun a b => a ≤ b) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (by intro a b c; simp; exact le_trans) (by intro a b; simp; exact le_total a b) (List.ofFn x)
    simpa using this
  set m := (K - 1) / 2 with hm
  have hmK : m < L.length := by rw [hlen]; omega
  have hmed : median x = L[m] := by
    unfold median
    rw [List.getD_eq_getElem _ _ hmK]
  have hcount : (Finset.univ.filter (fun k => ε ≤ |x k - μ|)).card = L.countP (fun a => decide (ε ≤ |a - μ|)) := by
    rw [hperm.countP_eq]
    exact card_filter_eq_countP x (fun a => ε ≤ |a - μ|)
  have hge : ∀ i (hi : m + i < L.length), L[m] ≤ L[m + i] := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · exact (List.pairwise_iff_getElem.1 hsort m (m+i) hmK hi (by omega))
  have hle : ∀ i (hi : i < L.length), i ≤ m → L[i] ≤ L[m] := by
    intro i hi him
    rcases him.lt_or_eq with hlt | rfl
    · exact (List.pairwise_iff_getElem.1 hsort i m hi hmK hlt)
    · exact le_rfl
  rw [hcount]
  rw [hmed] at h
  rcases le_abs'.1 h with h1 | h1
  · -- L[m] ≤ μ - ε
    have : (L.take (m+1)).countP (fun a => decide (ε ≤ |a - μ|)) = m + 1 := by
      have h2 : (L.take (m+1)).countP (fun a => decide (ε ≤ |a - μ|)) = (L.take (m+1)).length := by
        rw [List.countP_eq_length]
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        simp only [List.length_take, lt_min_iff] at hi
        rw [List.getElem_take]
        have := hle i hi.2 (by omega)
        simp only [decide_eq_true_eq]
        rw [le_abs']; left; linarith
      rw [h2]; simp; omega
    have := ((List.take_sublist (m+1) L).countP_le (p := fun a => decide (ε ≤ |a - μ|)))
    omega
  · have : (L.drop m).countP (fun a => decide (ε ≤ |a - μ|)) = K - m := by
      have h2 : (L.drop m).countP (fun a => decide (ε ≤ |a - μ|)) = (L.drop m).length := by
        rw [List.countP_eq_length]
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        simp only [List.length_drop] at hi
        rw [List.getElem_drop]
        have := hge i (by omega)
        simp only [decide_eq_true_eq]
        rw [le_abs']; right; linarith
      rw [h2]; simp [hlen]
    have := ((List.drop_sublist m L).countP_le (p := fun a => decide (ε ≤ |a - μ|)))
    omega

theorem block_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K N : ℕ} (Xs : Fin K → Fin N → Ω → ℝ) (hmeas : ∀ k j, Measurable (Xs k j))
    (hind : iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (B : Fin K → Set Ω)
    (hB : ∀ k, MeasurableSet[⨆ j, MeasurableSpace.comap (Xs k j) inferInstance] (B k))
    (S : Finset (Fin K)) : P (⋂ k ∈ S, B k) = ∏ k ∈ S, P (B k) := by
  have hI := hind.iIndep
  have hle : ∀ p : Fin K × Fin N, MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ) ≤ mΩ := by
    intro p
    exact (hmeas p.1 p.2).comap_le
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hind2 := indep_iSup_of_disjoint hle hI (S := {p : Fin K × Fin N | p.1 = a})
      (T := {p | p.1 ∈ S}) (by
        rw [Set.disjoint_left]; intro p hp hp'; simp at hp hp'; exact ha (hp ▸ hp'))
    have h1 : MeasurableSet[⨆ p ∈ {p : Fin K × Fin N | p.1 = a}, MeasurableSpace.comap (Xs p.1 p.2) inferInstance] (B a) := by
      have hh : (⨆ j, MeasurableSpace.comap (Xs a j) (inferInstance : MeasurableSpace ℝ)) ≤ ⨆ p ∈ {p : Fin K × Fin N | p.1 = a}, MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ) := by
        refine iSup_le fun j => ?_
        exact le_iSup₂ (f := fun (p : Fin K × Fin N) (_ : p ∈ {p : Fin K × Fin N | p.1 = a}) => MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ)) (a, j) (by simp)
      exact hh _ (hB a)
    have h2 : MeasurableSet[⨆ p ∈ {p : Fin K × Fin N | p.1 ∈ S}, MeasurableSpace.comap (Xs p.1 p.2) inferInstance] (⋂ k ∈ S, B k) := by
      refine @MeasurableSet.biInter _ _ (⨆ p ∈ {p : Fin K × Fin N | p.1 ∈ S}, MeasurableSpace.comap (Xs p.1 p.2) inferInstance) _ _ S.countable_toSet fun k hk => ?_
      have hh : (⨆ j, MeasurableSpace.comap (Xs k j) (inferInstance : MeasurableSpace ℝ)) ≤ ⨆ p ∈ {p : Fin K × Fin N | p.1 ∈ S}, MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ) := by
        refine iSup_le fun j => ?_
        exact le_iSup₂ (f := fun (p : Fin K × Fin N) (_ : p ∈ {p : Fin K × Fin N | p.1 ∈ S}) => MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ)) (k, j) (by simpa using hk)
      exact hh _ (hB k)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
    exact (Indep_iff _ _ _).1 hind2 _ _ h1 h2

theorem batch_cheb {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ)
    (hind : iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * variance X P₀ / ε ^ 2 ≤ N) (k : Fin K) :
    P.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - ∫ x, X x ∂P₀|} ≤ 1 / 34 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : ∀ j, MemLp (Xs k j) 2 P := fun j => (hid k j).symm.memLp_snd hX
  have hsum : MemLp (∑ j, Xs k j) 2 P := memLp_finset_sum' _ (fun j _ => hmem j)
  have hY : MemLp (fun ω => (1 / (N : ℝ)) * ∑ j, Xs k j ω) 2 P := by
    have := hsum.const_mul (1 / (N : ℝ))
    refine this.ae_eq ?_ 
    exact Filter.Eventually.of_forall (fun ω => by simp)
  have hmean : ∫ ω, (1 / (N : ℝ)) * ∑ j, Xs k j ω ∂P = ∫ x, X x ∂P₀ := by
    rw [integral_const_mul, integral_finset_sum]
    · simp_rw [(hid k _).integral_eq]
      simp
      field_simp
    · intro j _; exact (hmem j).integrable (by norm_num)
  have hvar : variance (fun ω => (1 / (N : ℝ)) * ∑ j, Xs k j ω) P = variance X P₀ / N := by
    rw [variance_const_mul]
    have : (fun ω => ∑ j, Xs k j ω) = ∑ j, Xs k j := by ext ω; simp
    rw [this, IndepFun.variance_sum (fun j _ => hmem j)]
    · simp_rw [(hid k _).variance_eq]
      simp
      field_simp
    · intro i _ j _ hij
      exact hind.indepFun (i := (k, i)) (j := (k, j)) (by simpa using hij)
  have hcheb := meas_ge_le_variance_div_sq hY hε
  rw [hmean, hvar] at hcheb
  have h34 : variance X P₀ / N / ε ^ 2 ≤ 1 / 34 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    nlinarith
  have hle : P.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - ∫ x, X x ∂P₀|} ≤ variance X P₀ / N / ε ^ 2 := by
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (div_nonneg (variance_nonneg _ _) hNpos.le) (sq_nonneg _)) hcheb
  linarith

theorem block_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {K N : ℕ} (Xs : Fin K → Fin N → Ω → ℝ)
    (c : ℝ) (ε : ℝ) (k : Fin K) :
    MeasurableSet[⨆ j, MeasurableSpace.comap (Xs k j) inferInstance]
      {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - c|} := by
  letI : MeasurableSpace Ω := ⨆ j, MeasurableSpace.comap (Xs k j) inferInstance
  have hj : ∀ j, Measurable (Xs k j) := fun j =>
    Measurable.of_comap_le (le_iSup (fun j => MeasurableSpace.comap (Xs k j) (inferInstance : MeasurableSpace ℝ)) j)
  have : Measurable (fun ω => |(1 / (N : ℝ)) * ∑ j, Xs k j ω - c|) :=
    continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ => hj j)).sub measurable_const)
  exact measurableSet_le measurable_const this

theorem comb_bound (K : ℕ) (hK : 1 ≤ K) (q : Fin K → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∀ k, q k ≤ 1/34) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ∏ k ∈ S, q k
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card),
      ∏ k ∈ S, q k ≤ (1/34 : ℝ) ^ ((K : ℝ) / 2) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    calc ∏ k ∈ S, q k ≤ ∏ k ∈ S, (1/34 : ℝ) := Finset.prod_le_prod (fun k _ => hq0 k) (fun k _ => hq k)
      _ = (1/34 : ℝ) ^ S.card := by simp
      _ = (1/34 : ℝ) ^ ((S.card : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (1/34 : ℝ) ^ ((K : ℝ) / 2) := by
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        have : (K : ℝ) ≤ 2 * S.card := by exact_mod_cast hS
        linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  have hcard : (Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card)).card ≤ 2 ^ K := by
    calc _ ≤ (Finset.univ : Finset (Finset (Fin K))).card := Finset.card_filter_le _ _
      _ = 2 ^ K := by simp
  have h2 : ((2:ℝ) ^ K) * (1/34 : ℝ) ^ ((K : ℝ) / 2) ≤ Real.exp (-(K : ℝ) / 2) := by
    have e4 : ((2:ℝ) ^ K) = (4 : ℝ) ^ ((K : ℝ) / 2) := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [show (2:ℝ) * ((K : ℝ) / 2) = (K : ℕ) by ring, Real.rpow_natCast]
    rw [e4, ← Real.mul_rpow (by norm_num) (by norm_num)]
    have : Real.exp (-(K : ℝ) / 2) = (Real.exp (-1)) ^ ((K : ℝ) / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [this]
    apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
    have := Real.exp_one_lt_d9
    rw [Real.exp_neg]
    rw [show (4:ℝ) * (1/34) = 2/17 by norm_num, le_inv_comm₀ (by norm_num) (by positivity)]
    · linarith
  have h3 : (0:ℝ) ≤ (1/34 : ℝ) ^ ((K : ℝ) / 2) := by positivity
  calc _ ≤ ((2:ℝ) ^ K) * (1/34 : ℝ) ^ ((K : ℝ) / 2) := by
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ h3
        exact_mod_cast hcard
    _ ≤ Real.exp (-(K : ℝ) / 2) := h2
    _ ≤ _ := by linarith [Real.exp_pos (-(K : ℝ) / 2)]

theorem mom_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ) (hmeas : ∀ k j, Measurable (Xs k j))
    (hind : iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * variance X P₀ / ε ^ 2 ≤ N) :
    P.real {ω | ε ≤ |ClassicalShadow.Linear.median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|}
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine measureReal_le_one.trans ?_
    simp
  set μ := ∫ x, X x ∂P₀ with hμ
  set B : Fin K → Set Ω := fun k => {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - μ|} with hB
  have hsub : {ω | ε ≤ |ClassicalShadow.Linear.median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - μ|} ⊆
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ⋂ k ∈ S, B k := by
    intro ω hω
    have := median_bad (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) μ ε hK hω
    refine Set.mem_iUnion₂.2 ⟨Finset.univ.filter (fun k => ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - μ|), ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
    · exact Set.mem_iInter₂.2 fun k hk => (Finset.mem_filter.1 hk).2
  have hBm : ∀ k, MeasurableSet (B k) := by
    intro k
    have hm := fun j => hmeas k j
    have : Measurable (fun ω => |(1 / (N : ℝ)) * ∑ j, Xs k j ω - μ|) :=
      continuous_abs.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum _ fun j _ => hm j)).sub measurable_const)
    exact measurableSet_le measurable_const this
  have hq : ∀ k, P.real (B k) ≤ 1 / 34 := fun k =>
    batch_cheb P P₀ X hX hN1 Xs hind hid ε hε hN k
  have hprod : ∀ S : Finset (Fin K), P.real (⋂ k ∈ S, B k) = ∏ k ∈ S, P.real (B k) := by
    intro S
    unfold Measure.real
    rw [block_indep P Xs hmeas hind B (fun k => block_meas Xs μ ε k) S, ENNReal.toReal_prod]
  calc _ ≤ P.real (⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ⋂ k ∈ S, B k) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), P.real (⋂ k ∈ S, B k) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ∏ k ∈ S, P.real (B k) := by
        simp_rw [hprod]
    _ ≤ _ := comb_bound K hK (fun k => P.real (B k)) (fun k => measureReal_nonneg) hq

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MeasureTheory.MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ)
    (hind : ProbabilityTheory.iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, ProbabilityTheory.IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * ProbabilityTheory.variance X P₀ / ε ^ 2 ≤ N) :
    P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|}
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  have hae : ∀ k j, ∃ f : Ω → ℝ, Measurable f ∧ Xs k j =ᵐ[P] f :=
    fun k j => (hid k j).aemeasurable_fst
  choose Xm hmeas heq using hae
  have hind' : iIndepFun (fun p : Fin K × Fin N => Xm p.1 p.2) P :=
    (iIndepFun_congr (fun p : Fin K × Fin N => heq p.1 p.2)).1 hind
  have hid' : ∀ k j, IdentDistrib (Xm k j) X P P₀ := fun k j =>
    ((IdentDistrib.of_ae_eq (hmeas k j).aemeasurable (heq k j).symm).trans (hid k j))
  have hall : ∀ᵐ ω ∂P, ∀ k j, Xs k j ω = Xm k j ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j; exact heq k j
  have key := mom_meas P P₀ X hX hN1 Xm hmeas hind' hid' ε hε hN
  have : P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|} =
      P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xm k j ω) - ∫ x, X x ∂P₀|} := by
    apply measureReal_congr
    filter_upwards [hall] with ω hω
    have hfun : (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xs k j ω) = (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xm k j ω) := by
      funext k; simp only [hω]
    show (ε ≤ |median (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|) = (ε ≤ |median (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xm k j ω) - ∫ x, X x ∂P₀|)
    rw [hfun]
  rw [this]; exact key
