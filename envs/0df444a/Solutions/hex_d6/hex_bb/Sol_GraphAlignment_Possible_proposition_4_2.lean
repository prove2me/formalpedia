-- Prove2me | solution 1 for GraphAlignment.Possible.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:12:51.383833+00:00
-- url     : https://prove2.me/submissions/661febec-35d0-404d-a2aa-1d444feb77e4

import Mathlib
import Definitions.hex_26.hex_1a.Def_GraphAlignment_Possible_Setting

namespace GraphAlignment.Possible
namespace P42

open Finset

variable {n : ℕ}

abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

lemma pLaw_sum0 (q s : ℝ) : ∑ x : Bool × Bool, pLaw q s x = 1 := by
  simp [Fintype.sum_prod_type, pLaw]; ring

lemma pLaw_nonneg0 (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (x : Bool × Bool) :
    0 ≤ pLaw q s x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [pLaw] <;> nlinarith

lemma cfgProb_nonneg0 {n : ℕ} (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (ω : Config n) :
    0 ≤ cfgProb q s ω :=
  Finset.prod_nonneg fun e _ => pLaw_nonneg0 q s hq hqs hs (ω e)

noncomputable def Ex (q s : ℝ) (f : Config n → ℝ) : ℝ := ∑ ω, cfgProb q s ω * f ω

lemma Ex_prod (q s : ℝ) (H : Edge n → Bool × Bool → ℝ) :
    Ex q s (fun ω => ∏ e, H e (ω e)) = ∏ e, ∑ x, pLaw q s x * H e x := by
  classical
  unfold Ex cfgProb
  rw [Fintype.prod_sum (fun e x => pLaw q s x * H e x)]
  simp [Finset.prod_mul_distrib]

lemma prod_erase_eq_prod_edges (i : Fin n) (F : Sym2 (Fin n) → ℝ) :
    ∏ j ∈ univ.erase i, F s(i, j) =
      ∏ e : Edge n, (if i ∈ e.1 then F e.1 else 1) := by
  classical
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun j hj => (⟨s(i, j), ?_⟩ : Edge n)) ?_ ?_ ?_ ?_
  · simp only [mem_erase, mem_univ, and_true] at hj
    simpa [Sym2.mk_isDiag_iff] using Ne.symm hj
  · intro j hj; simp
  · intro a ha b hb h
    simp only [Subtype.mk.injEq] at h
    exact Sym2.congr_right.mp h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨Sym2.Mem.other he, ?_, ?_⟩
    · simp only [mem_erase, mem_univ, and_true]
      intro h
      apply e.2
      have := Sym2.other_spec he
      rw [← this, h]; simp
    · apply Subtype.ext; exact Sym2.other_spec he
  · intro j hj; rfl

lemma card_edges_at (i : Fin n) (c : ℝ) :
    ∏ e : Edge n, (if i ∈ e.1 then c else 1) = c ^ (n - 1) := by
  rw [← prod_erase_eq_prod_edges i (fun _ => c)]
  simp [Finset.card_erase_of_mem]


/-- intersection-edge indicator on `Sym2` -/
def X (ω : Config n) (e : Sym2 (Fin n)) : Bool :=
  if h : e.IsDiag then false else ((ω ⟨e, h⟩).1 && (ω ⟨e, h⟩).2)

lemma AB'_eq_X (ω : Config n) (i j : Fin n) : (A ω i j && B' ω i j) = X ω s(i, j) := by
  by_cases h : i = j
  · subst h; simp [A, B', X]
  · simp [A, B', X, h, Sym2.mk_isDiag_iff]

noncomputable def deg (ω : Config n) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, (if A ω i j && B' ω i j then (1:ℝ) else 0)

noncomputable def hf (x : Bool × Bool) : ℝ :=
  Real.exp (-(Real.log 2) * (if x.1 && x.2 then 1 else 0))

noncomputable def g (i : Fin n) (e : Edge n) (x : Bool × Bool) : ℝ :=
  if i ∈ e.1 then hf x else 1

noncomputable def w (lam : ℝ) (ω : Config n) (i : Fin n) : ℝ :=
  Real.exp (Real.log 2 * (lam / 2 - deg ω i))

lemma w_eq (lam : ℝ) (ω : Config n) (i : Fin n) :
    w lam ω i = Real.exp (Real.log 2 * (lam / 2)) * ∏ e : Edge n, g i e (ω e) := by
  unfold w deg
  rw [mul_sub, Real.exp_sub, div_eq_mul_inv, Finset.mul_sum, Real.exp_sum]
  congr 1
  rw [← Finset.prod_inv_distrib]
  have := prod_erase_eq_prod_edges i
    (fun e => (Real.exp (Real.log 2 * (if X ω e then 1 else 0)))⁻¹)
  simp only [AB'_eq_X]
  rw [this]
  apply Finset.prod_congr rfl
  intro e _
  unfold g hf
  split_ifs <;> simp_all [X, e.2, Real.exp_neg]

lemma hf_tt : hf (true, true) = 1 / 2 := by
  simp [hf, Real.exp_neg, Real.exp_log]

lemma m1_eq (q s : ℝ) : ∑ x, pLaw q s x * hf x = 1 - q * s / 2 := by
  simp [Fintype.sum_prod_type, pLaw, hf, Real.exp_neg, Real.exp_log]; ring

lemma m2_eq (q s : ℝ) : ∑ x, pLaw q s x * (hf x * hf x) = 1 - 3 * (q * s) / 4 := by
  simp [Fintype.sum_prod_type, pLaw, hf, Real.exp_neg, Real.exp_log]; ring

lemma Ex_const_mul (q s c : ℝ) (f : Config n → ℝ) :
    Ex q s (fun ω => c * f ω) = c * Ex q s f := by
  unfold Ex; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring

lemma Ex_w (q s lam : ℝ) (i : Fin n) :
    Ex q s (fun ω => w lam ω i) =
      Real.exp (Real.log 2 * (lam / 2)) * (1 - q * s / 2) ^ (n - 1) := by
  simp_rw [w_eq]
  rw [Ex_const_mul, Ex_prod]
  congr 1
  rw [← card_edges_at i (1 - q * s / 2)]
  apply Finset.prod_congr rfl
  intro e _
  unfold g
  split_ifs
  · exact m1_eq q s
  · simp [pLaw_sum0]


lemma hf_nonneg (x : Bool × Bool) : 0 ≤ hf x := (Real.exp_pos _).le

lemma ww_eq (lam : ℝ) (ω : Config n) (i j : Fin n) :
    w lam ω i * w lam ω j = Real.exp (Real.log 2 * (lam / 2)) ^ 2 *
      ∏ e : Edge n, (g i e (ω e) * g j e (ω e)) := by
  rw [w_eq, w_eq, Finset.prod_mul_distrib]; ring

lemma Ex_ww_self (q s lam : ℝ) (i : Fin n) :
    Ex q s (fun ω => w lam ω i * w lam ω i) =
      Real.exp (Real.log 2 * (lam / 2)) ^ 2 * (1 - 3 * (q * s) / 4) ^ (n - 1) := by
  simp_rw [ww_eq]
  rw [Ex_const_mul, Ex_prod q s (fun e x => g i e x * g i e x)]
  congr 1
  rw [← card_edges_at i (1 - 3 * (q * s) / 4)]
  apply Finset.prod_congr rfl
  intro e _
  unfold g
  split_ifs
  · exact m2_eq q s
  · simp [pLaw_sum0]

lemma Ex_ww_ne (q s lam : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (i j : Fin n)
    (hij : i ≠ j) :
    Ex q s (fun ω => w lam ω i * w lam ω j) ≤
      (1 + q * s) * (Ex q s (fun ω => w lam ω i) * Ex q s (fun ω => w lam ω j)) := by
  classical
  have hp0 : 0 ≤ q * s := mul_nonneg hq (hq.trans hqs.le)
  have hp1 : q * s ≤ 1 := by nlinarith
  simp_rw [ww_eq]
  rw [Ex_const_mul, Ex_prod q s (fun e x => g i e x * g j e x), Ex_w, Ex_w]
  set K := Real.exp (Real.log 2 * (lam / 2))
  set m := 1 - q * s / 2 with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have key : ∏ e : Edge n, ∑ x, pLaw q s x * (g i e x * g j e x) ≤
      (1 + q * s) * (∏ e : Edge n, (if i ∈ e.1 then m else 1)) *
        (∏ e : Edge n, (if j ∈ e.1 then m else 1)) := by
    have hr : ∏ e : Edge n, (if i ∈ e.1 ∧ j ∈ e.1 then 1 + q * s else 1) ≤ 1 + q * s := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hc : (Finset.univ.filter fun e : Edge n => i ∈ e.1 ∧ j ∈ e.1).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        apply Subtype.ext
        rw [(Sym2.mem_and_mem_iff hij).mp ha, (Sym2.mem_and_mem_iff hij).mp hb]
      calc (1 + q * s) ^ _ ≤ (1 + q * s) ^ 1 := pow_le_pow_right₀ (by linarith) hc
        _ = 1 + q * s := pow_one _
    calc ∏ e : Edge n, ∑ x, pLaw q s x * (g i e x * g j e x)
        ≤ ∏ e : Edge n, ((if i ∈ e.1 ∧ j ∈ e.1 then 1 + q * s else 1) *
            ((if i ∈ e.1 then m else 1) * (if j ∈ e.1 then m else 1))) := by
          apply Finset.prod_le_prod
          · intro e _
            apply Finset.sum_nonneg; intro x _
            apply mul_nonneg (pLaw_nonneg0 q s hq hqs hs x)
            unfold g hf; split_ifs <;> positivity
          · intro e _
            unfold g
            by_cases hi : i ∈ e.1 <;> by_cases hj : j ∈ e.1
            · simp only [hi, hj, if_true, and_self]
              rw [m2_eq, hm]
              have h3 : 0 ≤ q * s * (3 - 3 * (q * s) + (q * s) ^ 2) :=
                mul_nonneg hp0 (by nlinarith)
              nlinarith
            · simp only [hi, hj, if_true, if_false, and_false, mul_one, one_mul]
              rw [m1_eq]
            · simp only [hi, hj, if_true, if_false, false_and, one_mul]
              rw [m1_eq]
            · simp [hi, hj, pLaw_sum0]
      _ = (∏ e : Edge n, (if i ∈ e.1 ∧ j ∈ e.1 then 1 + q * s else 1)) *
            ((∏ e : Edge n, (if i ∈ e.1 then m else 1)) *
              (∏ e : Edge n, (if j ∈ e.1 then m else 1))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ ≤ (1 + q * s) * ((∏ e : Edge n, (if i ∈ e.1 then m else 1)) *
              (∏ e : Edge n, (if j ∈ e.1 then m else 1))) := by
          apply mul_le_mul_of_nonneg_right hr
          apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro e _ <;> split_ifs <;> linarith
      _ = _ := by ring
  rw [card_edges_at, card_edges_at] at key
  have hK : 0 ≤ K ^ 2 := sq_nonneg K
  calc K ^ 2 * ∏ e : Edge n, ∑ x, pLaw q s x * (g i e x * g j e x)
      ≤ K ^ 2 * ((1 + q * s) * m ^ (n - 1) * m ^ (n - 1)) := mul_le_mul_of_nonneg_left key hK
    _ = _ := by ring


noncomputable def Nt (lam : ℝ) (ω : Config n) : ℝ := ∑ i, w lam ω i

lemma Ex_sum {ι : Type*} (q s : ℝ) (t : Finset ι) (f : ι → Config n → ℝ) :
    Ex q s (fun ω => ∑ i ∈ t, f i ω) = ∑ i ∈ t, Ex q s (f i) := by
  unfold Ex; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

lemma Ex_Nt_sq (q s lam : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) :
    Ex q s (fun ω : Config n => Nt lam ω ^ 2) ≤
      n * (Real.exp (Real.log 2 * (lam / 2)) ^ 2 * (1 - 3 * (q * s) / 4) ^ (n - 1)) +
        (1 + q * s) * Ex q s (Nt (n := n) lam) ^ 2 := by
  classical
  have hp0 : 0 ≤ q * s := mul_nonneg hq (hq.trans hqs.le)
  have e1 : (fun ω : Config n => Nt lam ω ^ 2) = fun ω => ∑ i, ∑ j, w lam ω i * w lam ω j := by
    funext ω; unfold Nt; rw [sq, Finset.sum_mul_sum]
  have e2 : Ex q s (Nt (n := n) lam) = ∑ i : Fin n, Ex q s (fun ω : Config n => w lam ω i) := by
    unfold Nt; rw [Ex_sum]
  rw [e1, Ex_sum]; simp_rw [Ex_sum]
  rw [e2]
  have hb : ∀ i j : Fin n, Ex q s (fun ω => w lam ω i * w lam ω j) ≤
      (if i = j then Real.exp (Real.log 2 * (lam / 2)) ^ 2 * (1 - 3 * (q * s) / 4) ^ (n - 1)
        else 0) + (1 + q * s) * (Ex q s (fun ω => w lam ω i) * Ex q s (fun ω => w lam ω j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Ex_ww_self]
      have : 0 ≤ (1 + q * s) * (Ex q s (fun ω => w lam ω i) * Ex q s (fun ω => w lam ω i)) :=
        mul_nonneg (by linarith) (mul_self_nonneg _)
      linarith
    · rw [if_neg hij, zero_add]; exact Ex_ww_ne q s lam hq hqs hs i j hij
  calc ∑ i, ∑ j, Ex q s (fun ω => w lam ω i * w lam ω j)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then Real.exp (Real.log 2 * (lam / 2)) ^ 2 *
          (1 - 3 * (q * s) / 4) ^ (n - 1) else 0) + (1 + q * s) *
            (Ex q s (fun ω => w lam ω i) * Ex q s (fun ω => w lam ω j))) := by
        gcongr with i _ j _; exact hb i j
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]

lemma Ex_one (q s : ℝ) : Ex q s (fun _ : Config n => (1:ℝ)) = 1 := by
  classical
  unfold Ex cfgProb
  simp only [mul_one]
  rw [← Fintype.prod_sum (fun _ x => pLaw q s x)]
  simp [pLaw_sum0]

lemma chebyshev (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (f : Config n → ℝ) (θ : ℝ)
    (hθ : Ex q s f < θ) :
    prob q s (fun ω => θ ≤ f ω) ≤
      (Ex q s (fun ω => f ω ^ 2) - Ex q s f ^ 2) / (θ - Ex q s f) ^ 2 := by
  classical
  set μ := Ex q s f with hμ
  have hpos : 0 < (θ - μ) ^ 2 := by have : 0 < θ - μ := by linarith
                                    positivity
  have key : prob q s (fun ω => θ ≤ f ω) ≤ Ex q s (fun ω => (f ω - μ) ^ 2 / (θ - μ) ^ 2) := by
    unfold prob Ex
    gcongr with ω
    · exact cfgProb_nonneg0 q s hq hqs hs ω
    · split_ifs with h
      · rw [le_div_iff₀ hpos, one_mul]
        have : θ - μ ≤ f ω - μ := by linarith
        have h0 : 0 ≤ θ - μ := by linarith
        nlinarith
      · positivity
  have e : Ex q s (fun ω => (f ω - μ) ^ 2 / (θ - μ) ^ 2) =
      (Ex q s (fun ω => f ω ^ 2) - 2 * μ * Ex q s f + μ ^ 2 * Ex q s (fun _ : Config n => (1:ℝ))) /
        (θ - μ) ^ 2 := by
    unfold Ex
    simp only []
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [e, Ex_one (n := n), ← hμ] at key
  convert key using 2; ring

lemma not_good_imp (q s α lam : ℝ) (πstar : Equiv.Perm (Fin n)) (ω : Config n)
    (hlam : lam = (n : ℝ) * q * s)
    (h : ¬ good n q s α (A ω) (B πstar ω) πstar) : (n : ℝ) * (1 - α) / 2 ≤ Nt lam ω := by
  classical
  unfold good at h
  push Not at h
  have hB : ∀ i j, B πstar ω (πstar i) (πstar j) = B' ω i j := by
    intro i j; simp [B]
  simp only [hB] at h
  set G := Finset.univ.filter fun i : Fin n => (n : ℝ) * q * s / 2 ≤
    ∑ j ∈ Finset.univ.erase i, (if A ω i j && B' ω i j then (1 : ℝ) else 0)
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => (n : ℝ) * q * s / 2 ≤
      ∑ j ∈ Finset.univ.erase i, (if A ω i j && B' ω i j then (1 : ℝ) else 0))
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hc' : ((G.card : ℕ) : ℝ) + ((Finset.univ.filter fun i : Fin n => ¬ ((n : ℝ) * q * s / 2 ≤
      ∑ j ∈ Finset.univ.erase i, (if A ω i j && B' ω i j then (1 : ℝ) else 0))).card : ℝ) = n := by
    rw [← Nat.cast_add]; exact congrArg _ hc
  have hle : ((Finset.univ.filter fun i : Fin n => ¬ ((n : ℝ) * q * s / 2 ≤
      ∑ j ∈ Finset.univ.erase i, (if A ω i j && B' ω i j then (1 : ℝ) else 0))).card : ℝ) ≤
      Nt lam ω := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    unfold Nt
    gcongr with i _
    split_ifs with hi
    · exact (Real.exp_pos _).le
    · rw [Nat.cast_one]
      unfold w deg
      apply Real.one_le_exp
      apply mul_nonneg (Real.log_nonneg (by norm_num))
      rw [hlam]; push Not at hi; linarith
  linarith


lemma prob_mono (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (E F : Config n → Prop)
    (h : ∀ ω, E ω → F ω) : prob q s E ≤ prob q s F := by
  classical
  unfold prob
  gcongr with ω
  · exact cfgProb_nonneg0 q s hq hqs hs ω
  · by_cases hE : E ω
    · simp [hE, h ω hE]
    · simp only [hE, if_false]; split_ifs <;> norm_num

lemma prob_compl (q s : ℝ) (E : Config n → Prop) :
    prob q s E = 1 - prob q s (fun ω => ¬ E ω) := by
  classical
  have h1 : ∑ ω : Config n, cfgProb q s ω = 1 := by simpa [Ex] using Ex_one (n := n) q s
  have : prob q s E + prob q s (fun ω => ¬ E ω) = 1 := by
    unfold prob; rw [← Finset.sum_add_distrib]
    trans ∑ ω : Config n, cfgProb q s ω
    · apply Finset.sum_congr rfl; intro ω _; by_cases hE : E ω <;> simp [hE]
    · exact h1
  linarith

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

lemma not_good_bound (q s α : ℝ) (hn : 1 ≤ n) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1)
    (hα : 0 < α ∧ α < 1) (hlam : 84 * Real.log (2 / (1 - α)) ≤ (n : ℝ) * q * s)
    (πstar : Equiv.Perm (Fin n)) :
    prob q s (fun ω : Config n => ¬ good n q s α (A ω) (B πstar ω) πstar) ≤
      16 * (Real.exp (3 / 4) / n + q * s) / (1 - α) ^ 2 := by
  classical
  set lam : ℝ := (n : ℝ) * q * s with hlamdef
  set p : ℝ := q * s with hpdef
  have hp0 : 0 ≤ p := mul_nonneg hq (hq.trans hqs.le)
  have hp1 : p ≤ 1 := by rw [hpdef]; nlinarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (n : ℝ) * p = lam := by rw [hlamdef, hpdef]; ring
  set r : ℝ := (1 - α) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r ≤ 1 / 2 := by rw [hr]; linarith
  set K : ℝ := Real.exp (Real.log 2 * (lam / 2)) with hK
  have hlog2 := Real.log_two_lt_d9
  -- the mean
  have hμ : Ex q s (Nt (n := n) lam) = n * (K * (1 - p / 2) ^ (n - 1)) := by
    unfold Nt; rw [Ex_sum]; simp_rw [Ex_w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : ∀ c : ℝ, 0 ≤ 1 - c * p → (1 - c * p) ^ (n - 1) ≤ Real.exp (-(c * (lam - p))) := by
    intro c hc
    have h1 : 1 - c * p ≤ Real.exp (-(c * p)) := by
      have := Real.add_one_le_exp (-(c * p)); linarith
    calc (1 - c * p) ^ (n - 1) ≤ Real.exp (-(c * p)) ^ (n - 1) := pow_le_pow_left₀ hc h1 _
      _ = Real.exp (-(c * (lam - p))) := by
        rw [← Real.exp_nat_mul]; congr 1
        rw [← hnp, Nat.cast_sub hn]; push_cast; ring
  have hL : 0 ≤ Real.log (2 / (1 - α)) := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hLr : Real.log (2 / (1 - α)) = -Real.log r := by
    rw [hr, ← Real.log_inv]; congr 1; field_simp
  have hmean : K * (1 - p / 2) ^ (n - 1) ≤ r / 2 := by
    have h1 := hpow (1 / 2) (by linarith)
    calc K * (1 - p / 2) ^ (n - 1) = K * (1 - 1 / 2 * p) ^ (n - 1) := by ring_nf
      _ ≤ K * Real.exp (-(1 / 2 * (lam - p))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (Real.log 2 * (lam / 2) - 1 / 2 * (lam - p)) := by
          rw [hK, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (1 / 2 + 12 * Real.log r) := by
          apply Real.exp_le_exp.mpr
          have : 84 * (-Real.log r) ≤ lam := by rw [← hLr]; exact hlam
          nlinarith
      _ = Real.exp (1 / 2) * r ^ 12 := by
          rw [Real.exp_add, show (12 : ℝ) * Real.log r = (12 : ℕ) * Real.log r by norm_num,
            ← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ 2 * (r * (1 / 2) ^ 11) := by
          have h11 : r ^ 11 ≤ (1 / 2) ^ 11 := pow_le_pow_left₀ hr0.le hr1 _
          have := exp_half_le_two
          calc Real.exp (1 / 2) * r ^ 12 = Real.exp (1 / 2) * (r * r ^ 11) := by ring
            _ ≤ 2 * (r * (1 / 2) ^ 11) := by
              apply mul_le_mul this _ (by positivity) (by norm_num)
              exact mul_le_mul_of_nonneg_left h11 hr0.le
      _ ≤ r / 2 := by nlinarith
  have hμle : Ex q s (Nt (n := n) lam) ≤ n * (r / 2) := by
    rw [hμ]; exact mul_le_mul_of_nonneg_left hmean (by positivity)
  have hμ0 : 0 ≤ Ex q s (Nt (n := n) lam) := by
    rw [hμ]; apply mul_nonneg (by positivity)
    apply mul_nonneg (Real.exp_pos _).le; apply pow_nonneg; linarith
  -- variance
  have hvar1 : K ^ 2 * (1 - 3 * p / 4) ^ (n - 1) ≤ Real.exp (3 / 4) := by
    have h1 := hpow (3 / 4) (by linarith)
    calc K ^ 2 * (1 - 3 * p / 4) ^ (n - 1) = K ^ 2 * (1 - 3 / 4 * p) ^ (n - 1) := by ring_nf
      _ ≤ K ^ 2 * Real.exp (-(3 / 4 * (lam - p))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = Real.exp (Real.log 2 * lam - 3 / 4 * (lam - p)) := by
          rw [hK, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (3 / 4) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ lam := by rw [← hnp]; positivity
          nlinarith
  have hsq := Ex_Nt_sq (n := n) q s lam hq hqs hs
  rw [← hpdef] at hsq
  have hθ : Ex q s (Nt (n := n) lam) < n * (1 - α) / 2 := by
    have : n * (r / 2) < n * (1 - α) / 2 := by rw [hr]; nlinarith
    linarith
  have hcheb := chebyshev q s hq hqs hs (Nt (n := n) lam) _ hθ
  have hmono := prob_mono q s hq hqs hs (fun ω : Config n => ¬ good n q s α (A ω) (B πstar ω) πstar)
    (fun ω => (n : ℝ) * (1 - α) / 2 ≤ Nt lam ω)
    (fun ω h => not_good_imp q s α lam πstar ω hlamdef h)
  refine hmono.trans (hcheb.trans ?_)
  set μ := Ex q s (Nt (n := n) lam)
  have hgap : n * r / 2 ≤ n * (1 - α) / 2 - μ := by rw [hr] at hμle ⊢; linarith
  have hgap0 : 0 < n * r / 2 := by positivity
  have hnum : Ex q s (fun ω : Config n => Nt lam ω ^ 2) - μ ^ 2 ≤
      n * Real.exp (3 / 4) + p * n ^ 2 := by
    have hμn : μ ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h0 : μ ≤ n := by
        have : (n : ℝ) * (r / 2) ≤ n := by
          have : r / 2 ≤ 1 := by linarith
          calc (n : ℝ) * (r / 2) ≤ n * 1 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = n := mul_one _
        linarith
      exact pow_le_pow_left₀ hμ0 h0 2
    have h2 : n * (K ^ 2 * (1 - 3 * p / 4) ^ (n - 1)) ≤ n * Real.exp (3 / 4) :=
      mul_le_mul_of_nonneg_left hvar1 (by positivity)
    have h4 : p * μ ^ 2 ≤ p * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hμn hp0
    have h3 : (1 - 3 * (q * s) / 4) = (1 - 3 * p / 4) := by rw [hpdef]
    rw [h3] at hsq
    have h5 : (1 + p) * μ ^ 2 = μ ^ 2 + p * μ ^ 2 := by ring
    linarith
  calc (Ex q s (fun ω : Config n => Nt lam ω ^ 2) - μ ^ 2) / (n * (1 - α) / 2 - μ) ^ 2
      ≤ (n * Real.exp (3 / 4) + p * n ^ 2) / (n * r / 2) ^ 2 := by
        apply div_le_div₀ (by positivity) hnum (by positivity)
        exact pow_le_pow_left₀ hgap0.le hgap 2
    _ = 16 * (Real.exp (3 / 4) / n + p) / (1 - α) ^ 2 := by
        rw [hr]; field_simp; ring


lemma prob_nonneg (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (E : Config n → Prop) :
    0 ≤ prob q s E := by
  classical
  unfold prob
  apply Finset.sum_nonneg; intro ω _
  apply mul_nonneg (cfgProb_nonneg0 q s hq hqs hs ω); split_ifs <;> norm_num

lemma prob_le_one (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (E : Config n → Prop) :
    prob q s E ≤ 1 := by
  rw [prob_compl]; linarith [prob_nonneg q s hq hqs hs (fun ω => ¬ E ω)]

end P42
end GraphAlignment.Possible

open GraphAlignment.Possible Filter Topology

theorem solution (α : ℝ) (hα : 0 < α ∧ α < 1) (q s : ℕ → ℝ)
    (hqs : ∀ n, 0 ≤ q n ∧ q n < s n ∧ s n ≤ 1)
    (h6 : ∃ βe > 0, ∃ γe > 0, ∀ᶠ n : ℕ in atTop, Cond6 α βe γe n (q n) (s n))
    (πstar : ∀ n : ℕ, Equiv.Perm (Fin n)) :
    Tendsto (fun n : ℕ => prob (q n) (s n)
        (fun ω : Config n => good n (q n) (s n) α (A ω) (B (πstar n) ω) (πstar n)))
      atTop (𝓝 1) := by
  obtain ⟨βe, hβe, γe, hγe, h6'⟩ := h6
  set b : ℕ → ℝ := fun n => 16 * (Real.exp (3 / 4) / n + (n : ℝ) ^ (-(2 * γe))) / (1 - α) ^ 2
    with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (3 / 4) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 * γe))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have := ((h1.add h2).const_mul 16).div_const ((1 - α) ^ 2)
    simpa [hbdef] using this
  have hlow : Tendsto (fun n => 1 - b n) atTop (𝓝 1) := by simpa using hb.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [h6', eventually_ge_atTop 1] with n hc hn
    obtain ⟨h0, h1, h2⟩ := hqs n
    rw [P42.prob_compl]
    have hl : 84 * Real.log (2 / (1 - α)) ≤ (n : ℝ) * q n * s n :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hc.1
    have hbd := P42.not_good_bound (q n) (s n) α hn h0 h1 h2 hα hl (πstar n)
    have hqsle : q n * s n ≤ (n : ℝ) ^ (-(2 * γe)) := by
      have := hc.2.2.2; rwa [neg_mul] at this
    have : 16 * (Real.exp (3 / 4) / n + q n * s n) / (1 - α) ^ 2 ≤ b n := by
      simp only [hbdef]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    linarith
  · filter_upwards with n
    obtain ⟨h0, h1, h2⟩ := hqs n
    exact P42.prob_le_one _ _ h0 h1 h2 _
