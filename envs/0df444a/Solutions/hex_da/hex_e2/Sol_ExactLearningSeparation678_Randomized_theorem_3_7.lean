-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:44:37.060388+00:00
-- url     : https://prove2.me/submissions/837533e4-de0c-4fe3-85e1-09b6c4b7e31e

import Theorems.hex_d0.hex_02.Thm_ExactLearningSeparation678_Randomized_lemma_3_8
import Theorems.hex_63.hex_6d.Thm_ExactLearningSeparation678_Randomized_lemma_3_10
import Theorems.hex_bc.hex_71.Thm_ExactLearningSeparation678_Randomized_lemma_3_11
import Theorems.hex_81.hex_f5.Thm_ExactLearningSeparation678_Randomized_lemma_3_12

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.T37

open ExactLearningSeparation678.Randomized
open QAlgorithms

lemma t_ge4 (m : Size) : 4 ≤ t m := by
  have := m.property
  simp only [t]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m.val := Nat.pow_le_pow_right (by norm_num) this

lemma chain (m : Size) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D) :
    realSuccess m D A ≤ (D + 1 : ℕ) / (t m : ℝ) ^ 6 + collisionError m D + epsilon m D := by
  have h1 := lemma_3_8 m D A hA
  have h2 := (lemma_3_10 m D A hA).2
  have h3 := (lemma_3_11 m D A hA).2
  have h4 := lemma_3_12 m D A hA
  linarith

lemma eps_bound (t D : ℕ) (ht : 1 ≤ t) (hD : (D : ℝ) ≤ (t : ℝ) ^ 3 / 10) :
    (D.choose t : ℝ) * (2 / (t : ℝ) ^ 2) ^ t ≤ (Real.exp 1 / 5) ^ t := by
  have hx : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : (D.choose t : ℝ) ≤ (D : ℝ) ^ t / (t.factorial : ℝ) := Nat.choose_le_pow_div t D
  have h2 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp (t : ℝ) (by positivity) t
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have ha : 0 ≤ (2 / (t : ℝ) ^ 2) ^ t := by positivity
  calc (D.choose t : ℝ) * (2 / (t : ℝ) ^ 2) ^ t
      ≤ (D : ℝ) ^ t / (t.factorial : ℝ) * (2 / (t : ℝ) ^ 2) ^ t :=
        mul_le_mul_of_nonneg_right h1 ha
    _ = ((D : ℝ) ^ t * (2 / (t : ℝ) ^ 2) ^ t / (t : ℝ) ^ t) *
          ((t : ℝ) ^ t / (t.factorial : ℝ)) := by
        field_simp
    _ ≤ ((D : ℝ) ^ t * (2 / (t : ℝ) ^ 2) ^ t / (t : ℝ) ^ t) * Real.exp t :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * Real.exp 1 * D / (t : ℝ) ^ 3) ^ t := by
        rw [← Real.exp_one_pow, ← mul_pow, ← div_pow, ← mul_pow]
        congr 1
        field_simp
        try ring
    _ ≤ (Real.exp 1 / 5) ^ t := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have he := Real.exp_pos 1
        have : 2 * Real.exp 1 * D ≤ 2 * Real.exp 1 * ((t : ℝ) ^ 3 / 10) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
        linarith

lemma coll_bound (t D : ℕ) (ht : 1 ≤ t) (hD : (D : ℝ) ≤ (t : ℝ) ^ 3 / 10) :
    (D.choose 2 : ℝ) / (t : ℝ) ^ 6 ≤ 1 / 200 := by
  have hx : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : (D.choose 2 : ℝ) ≤ (D : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) := Nat.choose_le_pow_div 2 D
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at h1
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have h3 : (D : ℝ) ^ 2 ≤ ((t : ℝ) ^ 3 / 10) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma small_sum (t D : ℕ) (ht : 4 ≤ t) (hD : (D : ℝ) ≤ (t : ℝ) ^ 3 / 10) (c e : ℝ)
    (hc : c ≤ 1 / 200) (he : e ≤ (Real.exp 1 / 5) ^ t) :
    ((D + 1 : ℕ) : ℝ) / (t : ℝ) ^ 6 + c + e < 2 / 3 := by
  have hx : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have ht3 : (64 : ℝ) ≤ (t : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this; linarith
  have h1 : ((D + 1 : ℕ) : ℝ) / (t : ℝ) ^ 6 ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (t : ℝ) ^ 6 = (t : ℝ) ^ 3 * (t : ℝ) ^ 3 := by ring
    nlinarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h2 : (Real.exp 1 / 5) ^ t ≤ Real.exp 1 / 5 := by
    apply pow_le_of_le_one (by positivity) (by linarith) (by omega)
  linarith

/-! ### Decision-tree helpers -/

lemma queryTrace_snd {X O : Type} (A : DecisionTree X Bool O) (f : X → Bool) :
    (queryTrace A f).2 = A.eval f := by
  induction A with
  | leaf o => rfl
  | node x next ih => simp only [queryTrace, DecisionTree.eval]; exact ih (f x)

noncomputable def defaultConcept (m : Size) : Concept m :=
  ⟨concept m (fun _ => 0, 0), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩

noncomputable def toConcept (m : Size) (h : Domain m → Bool) : Concept m :=
  if hh : h ∈ conceptClass m then ⟨h, hh⟩ else defaultConcept m

noncomputable def convTree (m : Size) :
    DecisionTree (Domain m) Bool (Domain m → Bool) → Learner m
  | .leaf h => .leaf (toConcept m h)
  | .node i next => .node i (fun b => convTree m (next b))

lemma convTree_eval (m : Size) (τ : DecisionTree (Domain m) Bool (Domain m → Bool))
    (f : Domain m → Bool) : (convTree m τ).eval f = toConcept m (τ.eval f) := by
  induction τ with
  | leaf h => rfl
  | node i next ih => simp only [convTree, DecisionTree.eval]; exact ih (f i)

lemma convTree_queries (m : Size) (τ : DecisionTree (Domain m) Bool (Domain m → Bool))
    (f : Domain m → Bool) : (convTree m τ).queries f = τ.queries f := by
  induction τ with
  | leaf h => rfl
  | node i next ih => simp only [convTree, DecisionTree.queries]; rw [ih (f i)]

/-- Full truth-table tree. -/
def allTree {ι : Type} [DecidableEq ι] : List ι → (ι → Bool) → DecisionTree ι Bool (ι → Bool)
  | [], acc => .leaf acc
  | i :: l, acc => .node i (fun b => allTree l (Function.update acc i b))

lemma allTree_eval {ι : Type} [DecidableEq ι] (l : List ι) (acc x : ι → Bool) :
    (allTree l acc).eval x = fun j => if j ∈ l then x j else acc j := by
  induction l generalizing acc with
  | nil => funext j; simp [allTree, DecisionTree.eval]
  | cons i l ih =>
    simp only [allTree, DecisionTree.eval]
    rw [ih]
    funext j
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp [hj]
      · simp [hj, hji, Function.update_of_ne hji]

lemma allTree_queries {ι : Type} [DecidableEq ι] (l : List ι) (acc x : ι → Bool) :
    (allTree l acc).queries x ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [allTree, DecisionTree.queries]
  | cons i l ih =>
    simp only [allTree, DecisionTree.queries, List.length_cons]
    have := ih (Function.update acc i (x i)); omega

lemma set_nonempty (m : Size) :
    {T : ℕ | ∃ R : RandDecisionTree (Domain m) Bool (Domain m → Bool), RandMakesAtMost R T ∧
      ∀ c ∈ conceptClass m, successProb R c c ≥ 2 / 3}.Nonempty := by
  refine ⟨(Finset.univ : Finset (Domain m)).toList.length,
    PMF.pure (allTree (Finset.univ : Finset (Domain m)).toList (fun _ => false)), ?_, ?_⟩
  · intro τ hτ x
    rw [PMF.support_pure, Set.mem_singleton_iff] at hτ
    subst hτ
    exact allTree_queries _ _ x
  · intro c _
    have : (allTree (Finset.univ : Finset (Domain m)).toList (fun _ => false)).eval c = c := by
      rw [allTree_eval]; funext j; simp
    simp only [successProb, PMF.pure_map, this, PMF.pure_apply, if_true, ENNReal.toReal_one]
    norm_num

/-- realSuccess of the converted tree dominates the fraction of parameters it identifies. -/
lemma conv_success (m : Size) (D : ℕ) (τ : DecisionTree (Domain m) Bool (Domain m → Bool)) :
    ((Finset.univ.filter fun p : Parameters m => τ.eval (concept m p) = concept m p).card : ℝ) /
      (Fintype.card (Parameters m) : ℝ) ≤ realSuccess m D (convTree m τ) := by
  unfold realSuccess probability
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_mul_inv, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : τ.eval (concept m p) = concept m p
  · have hrec : ((record D (convTree m τ) (concept m p)).2).val = concept m p := by
      simp only [record, queryTrace_snd, convTree_eval, toConcept]
      rw [hp, dif_pos (show concept m p ∈ conceptClass m from
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)]
    rw [if_pos hp, if_pos hrec]; simp
  · rw [if_neg hp]
    split_ifs <;> positivity

/-- Averaging a PMF of deterministic algorithms over finitely many inputs. -/
lemma sum_map_le {α Tr P : Type} [Fintype P] [DecidableEq α] (Rt : PMF Tr) (ev : Tr → P → α)
    (c : P → α) (B : ℝ) (hB0 : 0 ≤ B)
    (hA : ∀ τ ∈ Rt.support, ((Finset.univ.filter fun p => ev τ p = c p).card : ℝ) ≤ B) :
    ∑ p, ((Rt.map fun τ => ev τ p) (c p)).toReal ≤ B := by
  rw [← ENNReal.toReal_sum (fun p _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (PMF.coe_le_one _ _))]
  apply ENNReal.toReal_le_of_le_ofReal hB0
  simp only [PMF.map_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  calc _ ≤ ∑' τ, Rt τ * ENNReal.ofReal B := by
        apply ENNReal.tsum_le_tsum
        intro τ
        by_cases hτ : τ ∈ Rt.support
        · have hk := hA τ hτ
          refine le_trans (le_of_eq (?_ : _ = Rt τ *
            (((Finset.univ.filter fun p => ev τ p = c p).card : ℕ) : ENNReal))) ?_
          · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro p _
            split_ifs with h1 h2 h2 <;> simp_all
          · gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hk
        · rw [PMF.mem_support_iff, not_not] at hτ
          simp [hτ]
    _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end ExactLearningSeparation678.Randomized.T37

open QAlgorithms ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.T37 in
theorem solution :
    (∀ (m : ExactLearningSeparation678.Randomized.Size) (D : ℕ)
      (A : ExactLearningSeparation678.Randomized.Learner m), A.MakesAtMost D →
      ExactLearningSeparation678.Randomized.realSuccess m D A ≤
        (D + 1 : ℕ) / (ExactLearningSeparation678.Randomized.t m : ℝ) ^ 6 +
          ExactLearningSeparation678.Randomized.collisionError m D +
          ExactLearningSeparation678.Randomized.epsilon m D) ∧
    (∃ m₀ : ℕ, ∀ m : ExactLearningSeparation678.Randomized.Size, m₀ ≤ m.val →
      (ExactLearningSeparation678.Randomized.t m : ℝ) ^ 3 / 10 <
        (ExactLearningSeparation678.Randomized.R m : ℝ) ∧
      ∀ (D : ℕ) (A : ExactLearningSeparation678.Randomized.Learner m), A.MakesAtMost D →
        (D : ℝ) ≤ (ExactLearningSeparation678.Randomized.t m : ℝ) ^ 3 / 10 →
        ExactLearningSeparation678.Randomized.collisionError m D ≤ 1 / 200 ∧
        ExactLearningSeparation678.Randomized.epsilon m D ≤ (Real.exp 1 / 5) ^
          ExactLearningSeparation678.Randomized.t m ∧
        ExactLearningSeparation678.Randomized.realSuccess m D A < 2 / 3) := by
  have hsmall : ∀ (m : Size) (D : ℕ) (A : Learner m), A.MakesAtMost D →
      (D : ℝ) ≤ (t m : ℝ) ^ 3 / 10 →
      collisionError m D ≤ 1 / 200 ∧ epsilon m D ≤ (Real.exp 1 / 5) ^ t m ∧
        realSuccess m D A < 2 / 3 := by
    intro m D A hA hD
    have ht := t_ge4 m
    have hc : collisionError m D ≤ 1 / 200 := coll_bound (t m) D (by omega) hD
    have he : epsilon m D ≤ (Real.exp 1 / 5) ^ t m := eps_bound (t m) D (by omega) hD
    refine ⟨hc, he, ?_⟩
    exact lt_of_le_of_lt (chain m D A hA) (small_sum (t m) D ht hD _ _ hc he)
  refine ⟨chain, 2, fun m _ => ⟨?_, hsmall m⟩⟩
  -- Yao's principle
  by_contra hcon
  push Not at hcon
  set D := R m with hDdef
  have hmem := Nat.sInf_mem (set_nonempty m)
  obtain ⟨Rt, hRt, hsucc⟩ := hmem
  -- uniform bound S0
  set S0 : ℝ := (D + 1 : ℕ) / (t m : ℝ) ^ 6 + collisionError m D +
    ExactLearningSeparation678.Randomized.epsilon m D with hS0
  have hS0lt : S0 < 2 / 3 := by
    have ht := t_ge4 m
    have hc : collisionError m D ≤ 1 / 200 := coll_bound (t m) D (by omega) hcon
    have he : epsilon m D ≤ (Real.exp 1 / 5) ^ t m := eps_bound (t m) D (by omega) hcon
    exact small_sum (t m) D ht hcon _ _ hc he
  set N : ℝ := (Fintype.card (Parameters m) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hS0nn : 0 ≤ S0 := by
    rw [hS0]; unfold ExactLearningSeparation678.Randomized.collisionError
      ExactLearningSeparation678.Randomized.epsilon; positivity
  -- Claim A
  have hA : ∀ τ ∈ Rt.support,
      ((Finset.univ.filter fun p : Parameters m => τ.eval (concept m p) = concept m p).card : ℝ)
        ≤ S0 * N := by
    intro τ hτ
    have hmk : (convTree m τ).MakesAtMost D := by
      intro x; rw [convTree_queries]; exact hRt τ hτ x
    have h1 := conv_success m D τ
    have h2 := chain m D (convTree m τ) hmk
    rw [div_le_iff₀ hNpos] at h1
    nlinarith
  -- Claim B
  have hB : ∑ p : Parameters m, successProb Rt (concept m p) (concept m p) ≤ S0 * N :=
    sum_map_le Rt (fun τ p => τ.eval (concept m p)) (fun p => concept m p) (S0 * N)
      (by positivity) hA
  -- Claim C
  have hC : (2 / 3) * N ≤ ∑ p : Parameters m, successProb Rt (concept m p) (concept m p) := by
    have : ∀ p : Parameters m, (2 / 3 : ℝ) ≤ successProb Rt (concept m p) (concept m p) :=
      fun p => hsucc _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    calc (2 / 3) * N = ∑ _p : Parameters m, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]; ring
      _ ≤ _ := Finset.sum_le_sum fun p _ => this p
  have := le_trans hC hB
  nlinarith
