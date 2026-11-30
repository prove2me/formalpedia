-- Prove2me | solution 1 for ConformalBeyondExchangeability.multiplicative_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:53:51.017149+00:00
-- url     : https://prove2.me/submissions/0083443b-ce55-4727-903b-5a7e369706f9

import Mathlib
import Definitions.hex_7e.hex_3e.Def_ConformalBeyondExchangeability_Basic

open MeasureTheory

namespace ConformalBeyondExchangeability

theorem _root_.solution {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n + 1) → Measure (X × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (alg : Alg X) (halg : IsSymmetric alg)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hwpos : 0 < ∑ i, w i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (Measurable (symResiduals (n := n) alg) →
      Measure.pi μ {z | (z (Fin.last n)).2 ∉ symFullSet alg w α z} ≤
        ENNReal.ofReal α / ENNReal.ofReal (1 - mixTerm μ w)) ∧
    (Measurable (symJackResiduals (n := n) alg) →
      Measure.pi μ {z | (z (Fin.last n)).2 ∉ symJackInterval alg w α z} ≤
        ENNReal.ofReal (2 * α) / ENNReal.ofReal (1 - mixTerm μ w)) := by
  classical
  have rangeMix (D D' : Measure (X × ℝ)) [IsProbabilityMeasure D] [IsProbabilityMeasure D'] :
      0 ≤ dmix D D' ∧ dmix D D' ≤ 1 := by
    let S := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ∃ R : Measure (X × ℝ), IsProbabilityMeasure R ∧
      D = ENNReal.ofReal (1-t) • D' + ENNReal.ofReal t • R}
    have h1 : (1 : ℝ) ∈ S := ⟨zero_le_one, le_rfl, D, inferInstance, by simp⟩
    have hl : ∀ t ∈ S, 0 ≤ t := fun t ht => ht.1
    exact ⟨le_csInf ⟨_, h1⟩ hl, csInf_le ⟨0, hl⟩ h1⟩
  have hnorm : ∑ i, w i / (∑ j, w j) = 1 := by
    rw [← Finset.sum_div, div_self hwpos.ne']
  have hmix : mixTerm μ w ≤ 1 := by
    rw [← hnorm]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (div_nonneg (hw i).1 hwpos.le) (rangeMix _ _).2
  have trivialBound (c : ℝ) (hc : 0 < c) (h : 1-mixTerm μ w ≤ c)
      (B : Set (Fin (n+1) → X × ℝ)) :
      Measure.pi μ B ≤ ENNReal.ofReal c / ENNReal.ofReal (1-mixTerm μ w) := by
    apply (prob_le_one).trans
    rw [ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hc))
      (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact ENNReal.ofReal_le_ofReal h
  have approxMix (D D' : Measure (X × ℝ)) [IsProbabilityMeasure D] [IsProbabilityMeasure D']
      (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t < dmix D D' + ε ∧
        ∃ R : Measure (X × ℝ), IsProbabilityMeasure R ∧
        D = ENNReal.ofReal (1-t) • D' + ENNReal.ofReal t • R := by
    let S := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ∃ R : Measure (X × ℝ), IsProbabilityMeasure R ∧
      D = ENNReal.ofReal (1-t) • D' + ENNReal.ofReal t • R}
    have h1 : (1:ℝ) ∈ S := ⟨zero_le_one, le_rfl, D, inferInstance, by simp⟩
    have hh : sInf S < dmix D D' + ε := by change dmix D D' < _; linarith
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (Set.nonempty_of_mem h1) hh
    exact ⟨t, ht.1, ht.2.1, ht', ht.2.2⟩
  have invariant (N : Fin (n+1) → Measure (X × ℝ)) [∀ j, IsProbabilityMeasure (N j)]
      (k : Fin (n+1)) (h : N k = N (Fin.last n)) :
      (Measure.pi N).map (swapData k) = Measure.pi N := by
    let σ := Equiv.swap k (Fin.last n)
    have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => X × ℝ) σ) = swapData k := by
      funext z j
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, swapData, swapIdx, σ]
    have he := Measure.pi_map_piCongrLeft (β := fun _ : Fin (n+1) => X × ℝ) σ N
    have hn : (fun j => N (σ j)) = N := by
      funext j
      by_cases hj : j = k
      · subst j
        simpa [σ] using h.symm
      by_cases hj' : j = Fin.last n
      · subst j
        simpa [σ] using h
      simp [σ, Equiv.swap_apply_of_ne_of_ne hj hj']
    rwa [e, hn] at he
  have average (L : Measure (Fin (n+1) → X × ℝ)) [IsProbabilityMeasure L]
      (v : Fin (n+1) → ℝ) (hv : ∀ j, 0 ≤ v j)
      (B : Set (Fin (n+1) → X × ℝ)) (E : Fin (n+1) → Set (Fin (n+1) → X × ℝ))
      (hE : ∀ j, MeasurableSet (E j)) (c : ℝ)
      (hswap : ∀ j, 0 < v j → L.map (swapData j) = L)
      (hincl : ∀ j, 0 < v j → B ⊆ swapData j ⁻¹' E j)
      (hcount : ∀ z, (∑ j, v j * (E j).indicator (fun _ => (1:ℝ)) z) ≤ c) :
      (∑ j, v j) * L.real B ≤ c := by
    have hint j : Integrable (fun z => v j * (E j).indicator (fun _ => (1:ℝ)) z) L :=
      ((integrable_const (1:ℝ)).indicator (hE j)).const_mul _
    calc
      _ = ∑ j, v j * L.real B := Finset.sum_mul _ _ _
      _ ≤ ∑ j, v j * L.real (E j) := by
        apply Finset.sum_le_sum
        intro j _
        rcases (hv j).eq_or_lt with hj | hj
        · simp [← hj]
        apply mul_le_mul_of_nonneg_left _ (hv j)
        have hm : Measurable (swapData (E := X × ℝ) j) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
        calc
          _ ≤ L.real (swapData j ⁻¹' E j) := measureReal_mono (hincl j hj)
          _ = (L.map (swapData j)).real (E j) := by simp [Measure.real, Measure.map_apply hm (hE j)]
          _ = _ := by rw [hswap j hj]
      _ = ∫ z, ∑ j, v j * (E j).indicator (fun _ => (1:ℝ)) z ∂L := by
        rw [integral_finsetSum _ fun j _ => hint j]
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul]
        congr 1
        exact (integral_indicator_one (μ := L) (hE j)).symm
      _ ≤ ∫ _, c ∂L := integral_mono (integrable_finsetSum _ fun j _ => hint j) (integrable_const _) hcount
      _ = _ := by simp
  have symVec (z : Fin (n+1) → X × ℝ) (k j : Fin (n+1)) :
      symResiduals alg (swapData k z) j = symResiduals alg z (swapIdx k j) := by
    unfold symResiduals
    have e : alg (List.ofFn (swapData k z)) = alg (List.ofFn z) := halg _ _ ((swapIdx k).ofFn_comp_perm z)
    rw [e]
    rfl
  have symMat (z : Fin (n+1) → X × ℝ) (k i j : Fin (n+1)) :
      symJackResiduals alg (swapData k z) i j =
        symJackResiduals alg z (swapIdx k i) (swapIdx k j) := by
    let σ := swapIdx k
    let q (x : Fin (n+1)) := decide (x ≠ σ i ∧ x ≠ σ j)
    have perm := (σ.map_finRange_perm.filter q).map z
    simp only [List.filter_map, List.map_map] at perm
    have eqp : (q ∘ σ) = fun x => decide (x ≠ i ∧ x ≠ j) := by
      funext x
      simp [q]
    rw [eqp] at perm
    simp only [symJackResiduals, Equiv.apply_eq_iff_eq]
    change ((List.finRange (n+1)).filter (fun x => decide (x ≠ i ∧ x ≠ j)) |>.map (swapData k z)).Perm _ at perm
    rw [halg _ _ perm]
    rfl
  have endpoints {m : ℕ} (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
      (l u : Fin m → EReal) (y : EReal)
      (h : ¬ (wQuantileUpper p l α ≤ y ∧ y ≤ wQuantile p u (1-α))) :
      1-α ≤ ∑ j, if y < l j ∨ u j < y then p j else 0 := by
    by_cases hl : wQuantileUpper p l α ≤ y
    · have hu : wQuantile p u (1-α) < y := lt_of_not_ge (fun hy => h ⟨hl, hy⟩)
      obtain ⟨q, hq, hqy⟩ := sInf_lt_iff.mp hu
      exact hq.trans (Finset.sum_le_sum fun j _ => by
        by_cases hj : u j ≤ q
        · simp [hj, hj.trans_lt hqy]
        · simp [hj]; split <;> simp [hp])
    · obtain ⟨q, hq, hyq⟩ := lt_sSup_iff.mp (lt_of_not_ge hl)
      change (∑ j, if l j < q then p j else 0) ≤ α at hq
      have hsplit : ∑ j, p j ≤ (∑ j, if l j < q then p j else 0) +
          ∑ j, if y < l j ∨ u j < y then p j else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : l j < q
        · simp [hj]; split <;> simp [hp]
        · simp [hj, hyq.trans_le (le_of_not_gt hj)]
      linarith
  have beats (y c r : ℝ) (hr : 0 ≤ r) (h : y < c-r ∨ c+r < y) : r < |y-c| := by
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith : y-c ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y-c)]
      linarith
  have tournament {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
      (hp1 : ∑ i, p i = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : Fin (n + 1) → Fin (n + 1) → ℝ) :
      ∑ i ∈ tournamentStrangeSet p α r, p i ≤ 2 * α := by
    classical
    set S := tournamentStrangeSet p α r with hS
    set P := ∑ i ∈ S, p i with hP
    have hP0 : 0 ≤ P := Finset.sum_nonneg (fun i _ => hp i)
    have hPc : ∑ i ∈ Sᶜ, p i = 1 - P := by
      rw [← hp1, ← Finset.sum_add_sum_compl S p]; ring
    set f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => p i * (if r j i < r i j then p j else 0) with hf
    have hmem : ∀ i ∈ S, 1 - α ≤ ∑ j, (if r j i < r i j then p j else 0) := by
      intro i hi
      simp only [hS, tournamentStrangeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have h1 : (1 - α) * P ≤ ∑ i ∈ S, ∑ j, f i j := by
      rw [hP, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [hf, ← Finset.mul_sum]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hmem i hi) (hp i)
    have hsplit : ∑ i ∈ S, ∑ j, f i j = ∑ i ∈ S, ∑ j ∈ S, f i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_sum_compl]
    have hfle : ∀ i j, f i j ≤ p i * p j := by
      intro i j
      simp only [hf]
      split_ifs
      · exact le_refl _
      · rw [mul_zero]; exact mul_nonneg (hp i) (hp j)
    have h2 : ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j ≤ P * (1 - P) := by
      calc _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, p i * p j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hfle i j
        _ = P * (1 - P) := by rw [← hPc, hP, Finset.sum_mul_sum]
    have h3 : 2 * ∑ i ∈ S, ∑ j ∈ S, f i j ≤ P * P := by
      have hsw : ∑ i ∈ S, ∑ j ∈ S, f i j = ∑ i ∈ S, ∑ j ∈ S, f j i := Finset.sum_comm
      have hpair : ∀ i j, f i j + f j i ≤ p i * p j := by
        intro i j
        simp only [hf]
        by_cases h : r j i < r i j
        · have h' : ¬ r i j < r j i := lt_asymm h
          rw [if_pos h, if_neg h']; simp
        · rw [if_neg h]
          split_ifs
          · linarith [mul_comm (p i) (p j)]
          · simp; exact mul_nonneg (hp i) (hp j)
      calc 2 * ∑ i ∈ S, ∑ j ∈ S, f i j
          = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by
            rw [two_mul]; nth_rewrite 2 [hsw]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
        _ ≤ ∑ i ∈ S, ∑ j ∈ S, p i * p j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
        _ = P * P := by rw [hP, Finset.sum_mul_sum]
    nlinarith

  have weights {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
      (∀ i, 0 ≤ normWeights w i) ∧ (∑ i, normWeights w i = 1) ∧
        (∀ i, normWeights w i ≤ normWeights w (Fin.last n)) := by
    have hD : 0 < ∑ j, w j + 1 := by
      have : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => (hw j).1
      linarith
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · simp only [normWeights]
      apply div_nonneg _ hD.le
      split_ifs
      · exact (hw _).1
      · exact zero_le_one
    · rw [Fin.sum_univ_castSucc]
      simp only [normWeights, Fin.val_castSucc, Fin.is_lt, dif_pos, Fin.val_last, lt_irrefl,
        dif_neg, not_false_eq_true]
      rw [← Finset.sum_div, ← add_div, div_self hD.ne']
    · simp only [normWeights, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
      apply div_le_div_of_nonneg_right _ hD.le
      split_ifs
      · exact (hw _).2
      · exact le_rfl

  obtain ⟨hp0, hp1, hpmax⟩ := weights w hw
  let p := normWeights w
  have rowSwap (k : Fin (n+1)) (win : Fin (n+1) → Prop)
      (hlast : ¬win (Fin.last n)) : (∑ j, if win j then p j else 0) ≤
        ∑ j, if win (swapIdx k j) then p j else 0 := by
    rw [← Equiv.sum_comp (swapIdx k) (fun j => if win (swapIdx k j) then p j else 0)]
    apply Finset.sum_le_sum
    intro j _
    simp only [swapIdx, Equiv.swap_apply_self]
    by_cases hj : win j
    · simp only [if_pos hj]
      by_cases hk : j = k
      · simpa [hk] using hpmax k
      · simp [Equiv.swap_apply_of_ne_of_ne hk (show j ≠ Fin.last n from fun e => hlast (e ▸ hj))]
    · simp [hj]
  have fullRow (k : Fin (n+1)) (z : Fin (n+1) → X × ℝ)
      (hz : (z (Fin.last n)).2 ∉ symFullSet alg w α z) :
      1-α ≤ ∑ j, if symResiduals alg (swapData k z) j < symResiduals alg (swapData k z) k
        then p j else 0 := by
    have hup : withTest z (z (Fin.last n)).2 = z := by simp [withTest]
    simp only [symFullSet, Set.mem_setOf_eq, hup, not_le] at hz
    obtain ⟨q,hq,hql⟩ := sInf_lt_iff.mp hz
    simp only [symVec, swapIdx, Equiv.swap_apply_left]
    apply le_trans hq
    apply le_trans _ (rowSwap k (fun j => symResiduals alg z j < symResiduals alg z (Fin.last n)) (lt_irrefl _))

    · apply Finset.sum_le_sum
      intro j _
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact False.elim (h₂ (EReal.coe_lt_coe_iff.mp (h₁.trans_lt hql)))
      · exact hp0 _
      · rfl
  have jackRow (k : Fin (n+1)) (z : Fin (n+1) → X × ℝ)
      (hz : (z (Fin.last n)).2 ∉ symJackInterval alg w α z) :
      1-α ≤ ∑ j, if symJackResiduals alg (swapData k z) j k <
        symJackResiduals alg (swapData k z) k j then p j else 0 := by
    have e := endpoints p hp0 hp1 _ _ _ hz
    simp only [symMat, swapIdx, Equiv.swap_apply_left]
    apply e.trans
    apply le_trans _ (rowSwap k (fun j => symJackResiduals alg z j (Fin.last n) <
      symJackResiduals alg z (Fin.last n) j) (lt_irrefl _))
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = Fin.last n
    · subst j
      simp
    simp only [if_neg hj]
    split_ifs with hb hr hr
    · rfl
    · exfalso
      apply hr
      simp only [symJackResiduals, if_neg hj]
      have eqp : (fun x : Fin (n+1) => decide (x ≠ Fin.last n ∧ x ≠ j)) =
          (fun x => decide (x ≠ j ∧ x ≠ Fin.last n)) := by simp [and_comm]
      rw [eqp, if_neg (Ne.symm hj)]
      apply beats _ _ _ (abs_nonneg _)
      simpa only [EReal.coe_lt_coe_iff, looModel] using hb
    · exact hp0 _
    · rfl
  have countFull (r : Fin (n+1) → ℝ) :
      (∑ k, if 1-α ≤ ∑ j, (if r j < r k then p j else 0) then p k else 0) ≤ α := by
    let S := Finset.univ.filter (fun k => 1-α ≤ ∑ j, if r j < r k then p j else 0)
    rw [← Finset.sum_filter]
    change ∑ k ∈ S, p k ≤ α
    rcases S.eq_empty_or_nonempty with he | he
    · simp [he,hα0.le]
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image r he
    have h := (Finset.mem_filter.mp hi).2
    have hc : (∑ j, if r j < r i then p j else 0) ≤ ∑ j ∈ Sᶜ, p j := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hp0 j)
      intro j hj
      exact Finset.mem_compl.mpr (fun hm => (Finset.mem_filter.mp hj).2.not_ge (hmin j hm))
    have ht := Finset.sum_add_sum_compl S p
    change ∑ j, p j = 1 at hp1
    linarith
  let rows (R : (Fin (n+1) → X × ℝ) → Fin (n+1) → Fin (n+1) → ℝ) (k : Fin (n+1)) :=
    {z | 1-α ≤ ∑ j, if R z j k < R z k j then p j else 0}
  have measRows (R : (Fin (n+1) → X × ℝ) → Fin (n+1) → Fin (n+1) → ℝ)
      (hR : Measurable R) (k : Fin (n+1)) : MeasurableSet (rows R k) := by
    apply measurableSet_le measurable_const
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (measurableSet_lt
      ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hR))
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hR))) measurable_const measurable_const
  have condBound (N : Fin (n+1) → Measure (X × ℝ)) [∀ j, IsProbabilityMeasure (N j)]
      (b : Fin n → Bool) (hb : ∀ i, b i = true → N i.castSucc = N (Fin.last n))
      (B : Set (Fin (n+1) → X × ℝ)) (E : Fin (n+1) → Set (Fin (n+1) → X × ℝ))
      (hE : ∀ j, MeasurableSet (E j)) (c : ℝ)
      (incl : ∀ j, B ⊆ swapData j ⁻¹' E j)
      (count : ∀ z, (∑ j, if z ∈ E j then p j else 0) ≤ c) :
      (Measure.pi N).real B ≤ c * invBernoulliRatio w b := by
    let active : Fin (n+1) → Bool := Fin.lastCases true b
    let v (j : Fin (n+1)) := if active j then p j else 0
    have hv j : 0 ≤ v j := by simp [v]; split <;> simp [hp0,p]
    have hs j (hj : 0 < v j) : N j = N (Fin.last n) := by
      induction j using Fin.lastCases with
      | last => rfl
      | cast i =>
        apply hb
        by_contra hn
        simp [v,active,hn] at hj
    have h := average (Measure.pi N) v hv B E hE c (fun j hj => invariant N j (hs j hj))
      (fun j _ => incl j) (fun z => (Finset.sum_le_sum (fun j _ => show
        v j * (E j).indicator (fun _ => (1:ℝ)) z ≤ (if z ∈ E j then p j else 0) by
          by_cases hm : z ∈ E j <;> simp [hm,v] <;> split <;> simp [p,hp0])).trans (count z))
    have hd : 0 < ∑ i, w i * (if b i then 1 else 0) + 1 := by
      have hn : 0 ≤ ∑ i, w i * (if b i then 1 else 0) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (by split <;> norm_num)
      linarith
    have hsum : ∑ j, v j = (∑ i, w i * (if b i then 1 else 0) + 1) / (∑ i, w i + 1) := by
      rw [Fin.sum_univ_castSucc, add_div, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      cases hh : b i <;> simp [v,active,hh,p,normWeights]
      simp [v,active,p,normWeights]
    rw [hsum, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < ∑ i, w i + 1)] at h
    unfold invBernoulliRatio
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm]
    exact h
  have invBound {n : ℕ} (p a : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hapos : 0 < ∑ i, a i) :
    (∑ i, a i + 1) / (∑ i, a i * p i + 1) ≤ bernoulliExp p (invBernoulliRatio a) ∧
      ENNReal.ofReal (bernoulliExp p (invBernoulliRatio a)) ≤
        ENNReal.ofReal (∑ i, a i) / ENNReal.ofReal (∑ i, a i * p i) := by
    classical
    let f (i : Fin n) (b : Bool) := if b then p i else 1 - p i
    let q (b : Fin n → Bool) := ∏ i, f i (b i)
    let S (b : Fin n → Bool) := ∑ i, a i * (if b i then 1 else 0)
    let M := ∑ i, a i * p i
    let A := ∑ i, a i
    have hq b : 0 ≤ q b := Finset.prod_nonneg fun i _ => by
      dsimp [f]
      split <;> linarith [(hp i).1, (hp i).2]
    have hnorm : ∑ b, q b = 1 := by
      simpa [q, f, Fintype.sum_bool] using (Fintype.prod_sum f).symm
    have hmean : ∑ b, q b * S b = M := by
      simp only [S, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      let g (j : Fin n) (v : Bool) := f j v * (if j = i then (if v then a i else 0) else 1)
      calc
        _ = ∑ b : Fin n → Bool, ∏ j, g j (b j) := by
          apply Finset.sum_congr rfl
          intro b _
          simp only [g, Finset.prod_mul_distrib, q, Finset.prod_ite_eq', Finset.mem_univ, if_true]
          cases b i <;> simp
        _ = ∏ j, ∑ v, g j v := (Fintype.prod_sum g).symm
        _ = _ := by
          have e j : ∑ v, g j v = if j = i then a i * p i else 1 := by
            by_cases h : j = i <;> simp [g, f, Fintype.sum_bool, h, mul_comm]
          simp_rw [e]
          simp
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (hp j).1
    have hS b : 0 ≤ S b := Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (by split <;> norm_num)
    change (A+1)/(M+1) ≤ ∑ b, q b * ((A+1)/(S b+1)) ∧ _
    constructor
    · have ht b : (A+1) * (2*(M+1)-(S b+1)) / (M+1)^2 ≤ (A+1)/(S b+1) := by
        have hs := hS b
        have hpos : 0 < A+1 := by dsimp [A]; linarith
        field_simp [show 0 < M+1 by linarith, show 0 < S b+1 by linarith]
        nlinarith [mul_nonneg hpos.le (sq_nonneg (M - S b))]
      calc
        _ = ∑ b, q b * ((A+1) * (2*(M+1)-(S b+1)) / (M+1)^2) := by
          have eqn b : q b * ((A+1) * (2*(M+1)-(S b+1)) / (M+1)^2) =
              ((2*M+1)*q b - q b * S b) * ((A+1)/(M+1)^2) := by ring
          simp_rw [eqn]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm, hmean]
          field_simp [show M+1 ≠ 0 by linarith]
          <;> ring
        _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ht b) (hq b)
    · by_cases hz : M = 0
      · change _ ≤ ENNReal.ofReal A / ENNReal.ofReal M
        rw [hz, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (show 0 < A from hapos))]
        exact le_top
      · have hm : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
        have ha0 : 0 < A := hapos
        let r := M/A
        have hr : 0 < r := div_pos hm ha0
        have hr1 : r ≤ 1 := by
          apply (div_le_one ha0).2
          exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (ha j).1 (hp j).2
        have cont b : Continuous (fun x : ℝ => q b * x ^ S b) :=
          continuous_const.mul (Real.continuous_rpow_const (hS b))
        have point (x : ℝ) (hx : 0 < x) : ∑ b, q b * x^S b ≤ (r*x+(1-r))^A := by
          let z j := (1-p j) + p j*x
          have hz' j : 0 ≤ z j := add_nonneg (sub_nonneg.mpr (hp j).2) (mul_nonneg (hp j).1 hx.le)
          calc
            _ = ∏ j, ((1-p j) + p j*x^a j) := by
              let g j (v : Bool) := f j v * x ^ (a j * (if v then 1 else 0))
              have eqn b : q b * x^S b = ∏ j, g j (b j) := by
                rw [show x^S b = _ from Real.rpow_sum_of_pos hx _ _, ← Finset.prod_mul_distrib]
              simp_rw [eqn]
              rw [← Fintype.prod_sum]
              simp [g, f, Fintype.sum_bool, add_comm]
            _ ≤ ∏ j, (z j)^(a j) := by
              apply Finset.prod_le_prod
              · intro j _
                exact add_nonneg (sub_nonneg.mpr (hp j).2) (mul_nonneg (hp j).1 (Real.rpow_nonneg hx.le _))
              intro j _
              have hh := (Real.concaveOn_rpow (ha j).1 (ha j).2).2
                (show (1:ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx.le)
                (sub_nonneg.mpr (hp j).2) (hp j).1 (sub_add_cancel 1 (p j))
              simpa [z, smul_eq_mul] using hh
            _ ≤ _ := by
              have hh := Real.geom_mean_le_arith_mean Finset.univ a z (fun j _ => (ha j).1) ha0 (fun j _ => hz' j)
              have eqn : (∑ j, a j*z j)/A = r*x+(1-r) := by
                have e j : a j*z j = a j - a j*p j + a j*p j*x := by dsimp [z]; ring
                simp_rw [e]
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
                change (A-M+M*x)/A = M/A*x+(1-M/A)
                field_simp
                <;> ring
              change (∏ j, z j^a j)^A⁻¹ ≤ _ at hh
              rw [eqn] at hh
              have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hz' j) _) _) hh ha0.le
              rwa [← Real.rpow_mul (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hz' j) _), inv_mul_cancel₀ ha0.ne', Real.rpow_one] at hh'
        have ig := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
          (Continuous.intervalIntegrable (continuous_finset_sum _ fun b _ => cont b) _ _)
          (Continuous.intervalIntegrable ((Real.continuous_rpow_const ha0.le).comp
            ((continuous_const.mul continuous_id).add continuous_const)) _ _)
          (fun x hx => point x hx.1)
        have eqInt b : (∫ x in (0:ℝ)..1, q b * x^S b) = q b / (S b+1) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hS b]))]
          simp [Real.zero_rpow (show S b+1 ≠ 0 by linarith [hS b]), div_eq_mul_inv]
        rw [intervalIntegral.integral_finsetSum (fun b _ => (cont b).intervalIntegrable _ _)] at ig
        simp_rw [eqInt] at ig
        change (∑ b, q b / (S b+1)) ≤ ∫ x in (0:ℝ)..1, (r*x+(1-r))^A at ig
        rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x^A) hr.ne' (1-r),
          integral_rpow (Or.inl (by linarith : -1 < A))] at ig
        simp only [mul_zero, zero_add, mul_one, add_sub_cancel, Real.one_rpow, smul_eq_mul] at ig
        have hv : 0 ≤ (1-r)^(A+1) := Real.rpow_nonneg (sub_nonneg.mpr hr1) _
        change ENNReal.ofReal (∑ b, q b * ((A+1)/(S b+1))) ≤ ENNReal.ofReal A / ENNReal.ofReal M
        rw [← ENNReal.ofReal_div_of_pos hm]
        apply ENNReal.ofReal_le_ofReal
        have e b : q b * ((A+1)/(S b+1)) = (q b / (S b+1)) * (A+1) := by ring
        simp_rw [e]
        rw [← Finset.sum_mul]
        calc
          _ ≤ (r⁻¹*((1-(1-r)^(A+1))/(A+1)))*(A+1) := mul_le_mul_of_nonneg_right ig (by linarith)
          _ ≤ A/M := by
            rw [mul_assoc, div_mul_cancel₀ _ (by linarith : A+1 ≠ 0)]
            change (M/A)⁻¹ * _ ≤ A/M
            rw [inv_div]
            exact mul_le_of_le_one_right (div_nonneg ha0.le hm.le) (by linarith)
  have combine (B : Set (Fin (n+1) → X × ℝ)) (c : ℝ) (hc : 0 < c)
      (cond : ∀ (N : Fin (n+1) → Measure (X × ℝ)) [∀ j, IsProbabilityMeasure (N j)]
        (b : Fin n → Bool), (∀ i, b i = true → N i.castSucc = N (Fin.last n)) →
        (Measure.pi N).real B ≤ c * invBernoulliRatio w b) :
      Measure.pi μ B ≤ ENNReal.ofReal c / ENNReal.ofReal (1-mixTerm μ w) := by
    by_cases htr : 1-mixTerm μ w ≤ c
    · exact trivialBound c hc htr B
    have hden : 0 < 1-mixTerm μ w := lt_trans hc (lt_of_not_ge htr)
    let A := ∑ i, w i
    have hA : 0 < A := hwpos
    let u := (Measure.pi μ).real B
    have hu : u ≤ 1 := measureReal_le_one
    have approximate (ε : ℝ) (he : 0 < ε) : u * (1-mixTerm μ w) ≤ c+ε := by
      choose t ht0 ht1 ht R hR heq using
        fun i : Fin n => approxMix (μ i.castSucc) (μ (Fin.last n)) ε he
      let s (i : Fin n) := 1-t i
      have hs i : 0 ≤ s i ∧ s i ≤ 1 := ⟨sub_nonneg.mpr (ht1 i), sub_le_self _ (ht0 i)⟩
      let q (i : Fin n) (d : Bool) := if d then s i else 1-s i
      have hq i d : 0 ≤ q i d := by cases d <;> simp [q,hs,sub_nonneg]
      let M (i : Fin n) (d : Bool) := if d then μ (Fin.last n) else R i
      let N (b : Fin n → Bool) : Fin (n+1) → Measure (X × ℝ) := Fin.lastCases (μ (Fin.last n)) (fun i => M i (b i))
      haveI : ∀ b j, IsProbabilityMeasure (N b j) := by
        intro b j
        induction j using Fin.lastCases with
        | last => simpa [N] using (inferInstance : IsProbabilityMeasure (μ (Fin.last n)))
        | cast i =>
          cases hh : b i <;> simp [N,M,hh,hR] <;> infer_instance
      let Q (b : Fin n → Bool) := ∏ i, q i (b i)
      have hQ b : 0 ≤ Q b := Finset.prod_nonneg fun i _ => hq _ _
      have mixEq : Measure.pi μ = ∑ b, ENNReal.ofReal (Q b) • Measure.pi (N b) := by
        apply Measure.pi_eq
        intro U _
        simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
        have train (i : Fin n) : μ i.castSucc (U i.castSucc) =
            ∑ d, ENNReal.ofReal (q i d) * M i d (U i.castSucc) := by
          rw [heq i, Measure.add_apply, Fintype.sum_bool]
          simp [q,M,s,Measure.smul_apply,add_comm]
        symm
        rw [Fin.prod_univ_castSucc]
        simp_rw [train]
        rw [Fintype.prod_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [Fin.prod_univ_castSucc]
        simp only [N,Fin.lastCases_castSucc,Fin.lastCases_last,Q,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => hq i (b i)),Finset.prod_mul_distrib,mul_assoc]
      have huB : u ≤ c * bernoulliExp s (invBernoulliRatio w) := by
        change (Measure.pi μ B).toReal ≤ _
        rw [mixEq,Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => by
          simp [Measure.smul_apply,smul_eq_mul,ENNReal.mul_ne_top,measure_ne_top])]
        unfold bernoulliExp
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro b _
        simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hQ b)]
        have hb := cond (N b) b (by intro i hi; simp [N,M,hi])
        calc
          _ ≤ Q b * (c * invBernoulliRatio w b) := mul_le_mul_of_nonneg_left hb (hQ b)
          _ = _ := by dsimp [Q,q]; ring
      let m := ∑ i, w i * s i
      have lower : A*(1-mixTerm μ w-ε) ≤ m := by
        have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
          mul_le_mul_of_nonneg_left (show 1-dmix (μ i.castSucc) (μ (Fin.last n))-ε ≤ s i by
            dsimp [s]; linarith [ht i]) (hw i).1)
        have hid : A * mixTerm μ w = ∑ i, w i * dmix (μ i.castSucc) (μ (Fin.last n)) := by
          unfold mixTerm
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by change A*(w i/A*_) = _; field_simp)
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul] at hh
        dsimp [m]
        apply le_trans _ hh
        change A * (1 - mixTerm μ w - ε) ≤ A - _ - A * ε
        rw [mul_sub,mul_sub,mul_one,hid]
      have hprod : u*m ≤ c*A := by
        by_cases hm : 0 < m
        · have h := (invBound s w hs hw hwpos).2
          rw [← ENNReal.ofReal_div_of_pos hm] at h
          have h' := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hA.le hm.le)).mp h
          have hh := huB.trans (mul_le_mul_of_nonneg_left h' hc.le)
          exact (le_div_iff₀ hm).mp (by simpa [mul_div_assoc,m,A] using hh)
        · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (le_of_not_gt hm)).trans
            (mul_nonneg hc.le hA.le)
      have hh := (mul_le_mul_of_nonneg_left lower (show 0 ≤ u from measureReal_nonneg)).trans hprod
      have hstep : u*(1-mixTerm μ w-ε) ≤ c := (mul_le_mul_iff_left₀ hA).mp (by nlinarith only [hh])
      nlinarith [mul_le_mul_of_nonneg_right hu he.le]
    have exactBound : u*(1-mixTerm μ w) ≤ c := le_of_forall_pos_le_add approximate
    rw [← ENNReal.ofReal_div_of_pos hden, ← ofReal_measureReal (μ := Measure.pi μ) (s := B)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hden).mpr exactBound)
  constructor
  · intro hR
    apply combine _ α hα0
    intro N hN b hb
    let R (z : Fin (n+1) → X × ℝ) (i j : Fin (n+1)) := symResiduals alg z i
    have hm : Measurable R := measurable_pi_lambda _ fun i =>
      measurable_pi_lambda _ fun _ => (measurable_pi_apply i).comp hR
    exact condBound N b hb _ (rows R) (measRows R hm) α (fun k z hz => fullRow k z hz)
      (fun z => countFull (symResiduals alg z))
  · intro hR
    apply combine _ _ (by positivity)
    intro N hN b hb
    apply condBound N b hb _ (rows (symJackResiduals alg)) (measRows _ hR) _
      (fun k z hz => jackRow k z hz)
    intro z
    simpa only [tournamentStrangeSet, Finset.sum_filter, rows, Set.mem_setOf_eq] using
      tournament p hp0 hp1 hα0 hα1 (symJackResiduals alg z)

end ConformalBeyondExchangeability
