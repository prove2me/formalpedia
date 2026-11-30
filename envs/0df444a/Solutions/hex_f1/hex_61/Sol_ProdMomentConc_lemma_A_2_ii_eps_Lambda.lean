-- Prove2me | solution 1 for ProdMomentConc.lemma_A_2_ii_eps_Lambda
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T07:43:53.533718+00:00
-- url     : https://prove2.me/submissions/cb8b7d7f-9270-4649-a335-4f064b4c2847

import Mathlib
import Definitions.hex_03.hex_8b.Def_ProdMomentConc_edgeCount
import Definitions.hex_81.hex_ce.Def_ProdMomentConc_kSubsetLaw
import Definitions.hex_70.hex_0d.Def_ProdMomentConc_maxInducedDeg

open MeasureTheory ProbabilityTheory

section -- SubsetInclusion


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem desc_factorial_ratio_le_pow (n k a : ℕ) (ak : a ≤ k) (kn : k ≤ n) :
    (k.descFactorial a : ℝ) / (n.descFactorial a : ℝ) ≤ ((k : ℝ)/(n : ℝ))^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have kv : a < k := by omega
    have nv : a < n := kv.trans_le kn
    have np : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have dp : (0 : ℝ) < ((n-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-a by omega)
    have shrink : ((k-a : ℕ) : ℝ)/((n-a : ℕ) : ℝ) ≤ (k : ℝ)/(n : ℝ) := by
      apply (div_le_div_iff₀ dp np).2
      rw [Nat.cast_sub kv.le,Nat.cast_sub nv.le]
      have h : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast kn
      nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
    simp only [Nat.descFactorial_succ,Nat.cast_mul]
    rw [mul_div_mul_comm,pow_succ']
    exact mul_le_mul shrink (ih (by omega)) (by positivity) (by positivity)

theorem choose_remainder_ratio_le_pow (n k a : ℕ) (ak : a ≤ k) (kn : k ≤ n) :
    ((n-a).choose (k-a) : ℝ) / (n.choose k : ℝ) ≤ ((k : ℝ)/(n : ℝ))^a := by
  have na : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (ak.trans kn)).ne'
  have nk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos kn).ne'
  have fac : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have divs : ((n-a).choose (k-a) : ℝ) / (n.choose k : ℝ) =
      (k.choose a : ℝ) / (n.choose a : ℝ) := by
    apply (div_eq_div_iff nk na).2
    exact_mod_cast (Nat.mul_comm _ _).trans ((Nat.choose_mul (n := n) ak).symm.trans (Nat.mul_comm _ _))
  rw [divs]
  have h := desc_factorial_ratio_le_pow n k a ak kn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ fac] at h
  exact h

/-- Containing a prescribed t-subset under uniform sampling is no likelier
than the product of the t marginal inclusion probabilities. -/
theorem subset_inclusion_probability_le (n k : ℕ) (kn : k ≤ n) (T : Finset (Fin n)) :
    (kSubsetLaw n k).real {S | T ⊆ S} ≤ ((k : ℝ)/(n : ℝ))^T.card := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  let A := U.powersetCard k
  let E := Finset.univ.filter fun S : Finset (Fin n) => T ⊆ S
  have coeA : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,U,Finset.mem_powersetCard]
  have coeE : {S : Finset (Fin n) | T ⊆ S} = (E : Set (Finset (Fin n))) := by
    ext S
    simp [E]
  have inter : A ∩ E = A.filter (T ⊆ ·) := by
    ext S
    simp [E]
  rw [kSubsetLaw,coeA,coeE,Measure.real,uniformOn_apply_finset,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,inter]
  by_cases ct : T.card ≤ k
  · have eq := Finset.card_filter_powersetCard_subset T U k (Finset.subset_univ T) ct
    change (↑(A.filter (T ⊆ ·)).card : ℝ) / (A.card : ℝ) ≤ _
    rw [eq]
    simpa only [A,U,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      using choose_remainder_ratio_le_pow n k T.card ct kn
  · have none : A.filter (T ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨inA,sub⟩ := Finset.mem_filter.mp hS
      have size := (Finset.mem_powersetCard.mp inA).2
      exact ct (size ▸ Finset.card_le_card sub)
    rw [none]
    simpa only [Finset.card_empty,Nat.cast_zero,zero_div] using
      (show (0 : ℝ) ≤ ((k : ℝ)/(n : ℝ))^T.card by positivity)

end ProdMomentConc.Regular

end

section -- DegreeUnion


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem edge_count_by_left {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    (∑ j : Fin m, (Finset.univ.filter (fun i => j ∈ P i)).card) = edgeCount P := by
  classical
  have total (i : Fin n) : (∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0) = (P i).card := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ j : Fin m, ∑ i : Fin n, if j ∈ P i then (1 : ℕ) else 0 := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [total,edgeCount]

theorem degree_union_bound {m n : ℕ} (P : Fin n → Finset (Fin m))
    (k d : ℕ) (kn : k ≤ n) :
    (kSubsetLaw n k).real {S | d < maxInducedDeg P S} ≤
      ∑ j : Fin m, (((Finset.univ.filter (fun i => j ∈ P i)).card.choose (d+1) : ℕ) : ℝ) *
        ((k : ℝ)/(n : ℝ))^(d+1) := by
  classical
  let U : Set (Finset (Fin n)) := {S | S.card = k}
  have domainNZ : U.Nonempty := by
    have h : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using kn)
    obtain ⟨S,hS⟩ := h
    exact ⟨S,(Finset.mem_powersetCard.mp hS).2⟩
  let ν := kSubsetLaw n k
  let : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn (Set.toFinite U) domainNZ
  let N (j : Fin m) := Finset.univ.filter (fun i => j ∈ P i)
  let A (T : Finset (Fin n)) : Set (Finset (Fin n)) := {S | T ⊆ S}
  let B (j : Fin m) : Set (Finset (Fin n)) := ⋃ T ∈ (N j).powersetCard (d+1), A T
  have exhibit : {S : Finset (Fin n) | d < maxInducedDeg P S} ⊆ ⋃ j, B j := by
    intro S bad
    change d < Finset.univ.sup (fun j : Fin m => (S.filter fun i => j ∈ P i).card) at bad
    obtain ⟨j,_,hj⟩ := Finset.lt_sup_iff.mp bad
    obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hj)
    have inN : T ⊆ N j := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (sub hi)).2⟩
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨T,?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨inN,sz⟩,?_⟩
    exact sub.trans (Finset.filter_subset _ _)
  have one (j : Fin m) :
      ν.real (B j) ≤ ((N j).card.choose (d+1) : ℝ) * ((k : ℝ)/(n : ℝ))^(d+1) := by
    calc
      _ ≤ ∑ T ∈ (N j).powersetCard (d+1), ν.real (A T) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _T ∈ (N j).powersetCard (d+1), ((k : ℝ)/(n : ℝ))^(d+1) := by
        apply Finset.sum_le_sum
        intro T hT
        have h := subset_inclusion_probability_le n k kn T
        rw [(Finset.mem_powersetCard.mp hT).2] at h
        exact h
      _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul]
  calc
    _ ≤ ν.real (⋃ j, B j) := measureReal_mono exhibit
    _ ≤ ∑ j,ν.real (B j) := measureReal_iUnion_fintype_le B
    _ ≤ _ := Finset.sum_le_sum fun j _ => one j

theorem degree_exponential_bound {n k d E ΔL : ℕ}
    (np : 0 < n) (kp : 0 < k) (Δpos : 0 < ΔL) (ep : 0 < E) :
    (((ΔL : ℝ)^d / ((d+1).factorial : ℝ)) * (E : ℝ)) *
        ((k : ℝ)/(n : ℝ))^(d+1) =
      Real.exp (-(((d : ℝ)+1) * Real.log ((n : ℝ)/((k : ℝ)*(ΔL : ℝ)))
        + Real.log ((d+1).factorial : ℝ) - Real.log ((E : ℝ)/(ΔL : ℝ)))) := by
  let x : ℝ := (n : ℝ)/((k : ℝ)*(ΔL : ℝ))
  let b : ℝ := (E : ℝ)/(ΔL : ℝ)
  have npos : (0 : ℝ) < n := by exact_mod_cast np
  have kpos : (0 : ℝ) < k := by exact_mod_cast kp
  have dpos : (0 : ℝ) < ΔL := by exact_mod_cast Δpos
  have facpos : (0 : ℝ) < ((d+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d+1)
  have xpos : 0 < x := by dsimp [x]; positivity
  have bpos : 0 < b := div_pos (by exact_mod_cast ep) dpos
  have hcast : ((d : ℝ)+1) = ((d+1 : ℕ) : ℝ) := by push_cast; rfl
  change _ = Real.exp (-(((d : ℝ)+1) * Real.log x +
    Real.log ((d+1).factorial : ℝ) - Real.log b))
  rw [hcast,neg_sub,Real.exp_sub,Real.exp_log bpos,Real.exp_add,Real.exp_nat_mul,
      Real.exp_log xpos,Real.exp_log facpos]
  dsimp [b,x]
  simp only [div_pow,mul_pow]
  rw [pow_succ (ΔL : ℝ)]
  field_simp [npos.ne',kpos.ne',dpos.ne',facpos.ne']
  <;> ring

theorem degree_tail_checked {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔL : ℕ)
    (hΔL : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ ΔL)
    (hused : ∀ j, ∃ i, j ∈ P i) (d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kSubsetLaw n k).real {S | d₀ < maxInducedDeg P S} ≤
      Real.exp (-(((d₀ : ℝ) + 1) * Real.log ((n : ℝ) / ((k : ℝ) * (ΔL : ℝ)))
        + Real.log ((d₀ + 1).factorial : ℝ) - Real.log (dL P * (m : ℝ) / (ΔL : ℝ)))) := by
  classical
  by_cases mm : m = 0
  · subst m
    have empty : {S : Finset (Fin n) | d₀ < maxInducedDeg P S} = ∅ := by
      ext S
      simp [maxInducedDeg]
    rw [empty]
    simpa using (Real.exp_nonneg (-(((d₀ : ℝ)+1) * Real.log
      ((n : ℝ)/((k : ℝ)*(ΔL : ℝ))) + Real.log ((d₀+1).factorial : ℝ) -
        Real.log (dL P*(0 : ℝ)/(ΔL : ℝ)))))
  let j₀ : Fin m := ⟨0,Nat.pos_of_ne_zero mm⟩
  obtain ⟨i₀,hij⟩ := hused j₀
  have np : 0 < n := by omega
  have kp : 0 < k := by omega
  have Δpos : 0 < ΔL :=
    (Finset.card_pos.mpr ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩).trans_le (hΔL j₀)
  have ep : 0 < edgeCount P := by
    exact (Finset.card_pos.mpr ⟨j₀,hij⟩).trans_le
      (Finset.single_le_sum (f := fun i => (P i).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i₀))
  let N (j : Fin m) := (Finset.univ.filter (fun i => j ∈ P i)).card
  let z : ℝ := ((k : ℝ)/(n : ℝ))^(d₀+1)
  let c : ℝ := (ΔL : ℝ)^d₀ / ((d₀+1).factorial : ℝ)
  have b (j : Fin m) : (N j).choose (d₀+1) ≤ c*(N j : ℝ) := by
    have power : (N j : ℝ)^d₀ ≤ (ΔL : ℝ)^d₀ := by
      exact_mod_cast Nat.pow_le_pow_left (hΔL j) d₀
    calc
      _ ≤ (N j : ℝ)^(d₀+1) / ((d₀+1).factorial : ℝ) := Nat.choose_le_pow_div _ _
      _ = ((N j : ℝ)^d₀ / ((d₀+1).factorial : ℝ)) * (N j : ℝ) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right power (by positivity))
        (by positivity)
  have counts : (∑ j : Fin m, (N j : ℝ)) = (edgeCount P : ℝ) := by
    exact_mod_cast edge_count_by_left P
  have dLP : dL P * (m : ℝ) = (edgeCount P : ℝ) := by
    simpa only [dL] using div_mul_cancel₀ (edgeCount P : ℝ) (by exact_mod_cast mm)
  rw [dLP]
  calc
    _ ≤ ∑ j : Fin m, ((N j).choose (d₀+1) : ℝ) * z := degree_union_bound P k d₀ hkn
    _ ≤ ∑ j : Fin m, c*(N j : ℝ)*z :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (b j) (by positivity)
    _ = c*(edgeCount P : ℝ)*z := by rw [← Finset.sum_mul,← Finset.mul_sum,counts]
    _ = _ := degree_exponential_bound np kp Δpos ep

end ProdMomentConc.Regular

end

open ProdMomentConc MeasureTheory ProbabilityTheory

theorem solution {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔL : ℕ)
    (hΔL : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ ΔL)
    (hused : ∀ j, ∃ i, j ∈ P i) (d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kSubsetLaw n k).real {S | d₀ < maxInducedDeg P S} ≤
      Real.exp (-(((d₀ : ℝ) + 1) * Real.log ((n : ℝ) / ((k : ℝ) * (ΔL : ℝ)))
        + Real.log ((d₀ + 1).factorial : ℝ) - Real.log (dL P * (m : ℝ) / (ΔL : ℝ)))) := @ProdMomentConc.Regular.degree_tail_checked m n P ΔL hΔL hused d₀ k hd₀ hk hkn
