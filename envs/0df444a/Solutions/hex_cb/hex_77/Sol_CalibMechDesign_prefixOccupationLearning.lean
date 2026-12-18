-- Prove2me | solution 1 for CalibMechDesign.prefixOccupationLearning
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:55:13.225634+00:00
-- url     : https://prove2.me/submissions/8e096585-6654-4a97-a19c-d268fb745f17

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
import Theorems.hex_4e.hex_06.Thm_CalibMechDesign_finitePosteriorEnergy
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Belief Ω) (P : (n : ℕ) → Ω → Word Θ A n → ℝ)
    (hP : ∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _)
    (hpre : ∀ k n (e : k ≤ n) s (h : Word Θ A k),
      ∑ x, (if take e x = h then P n s x else 0) = P k s h)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ (k : ℕ) (q : Word Θ A k → Belief Ω), (∀ h s, (∑ j, P k j h) * (q h).val s = P k s h) ∧
      ∀ T, k ≤ T → ∀ s t a,
        ∑ h, |marked P h T s t a - (q h).val s * ∑ j, marked P h T j t a| ≤ δ := by
  classical
  let m n (x : Word Θ A n) := ∑ s, P n s x
  have hn n s x : 0 ≤ P n s x := (hP n).1 (s,x)
  have hm0 n x : 0 ≤ m n x := sum_nonneg fun s _ => hn n s x
  have hle n s x : P n s x ≤ m n x := single_le_sum (fun i _ => hn n i x) (mem_univ s)
  have hm n : m n ∈ stdSimplex ℝ _ := ⟨hm0 n,by
    rw [show ∑ x, m n x = ∑ s, ∑ x, P n s x from sum_comm]
    simpa only [Fintype.sum_prod_type] using (hP n).2⟩
  let q n (x : Word Θ A n) : Belief Ω := if h : m n x = 0 then p else
    ⟨fun s => P n s x / m n x,fun s => div_nonneg (hn ..) (hm0 ..),by rw [← sum_div]; exact div_self h⟩
  have hq n x s : m n x * (q n x).val s = P n s x := by
    by_cases h : m n x = 0
    · simp only [q,dif_pos h,h,zero_mul]; exact le_antisymm (hn ..) ((hle n s x).trans_eq h)
    · simp only [q,dif_neg h]; field_simp
  let E n s := ∑ x, m n x * ((q n x).val s)^2
  have refineE k n (e : k ≤ n) s := finitePosteriorEnergy (m n) (hm n) (take (X := Θ × A) e)
    (fun x => (q n x).val s) (fun h => (q k h).val s) (m k)
    (fun h => by
      have eqx (x : Word Θ A n) : (if take e x = h then m n x else 0) = ∑ s, if take e x = h then P n s x else 0 := by by_cases ex : take e x = h <;> simp [ex,m]
      calc
        _ = ∑ x : Word Θ A n, ∑ s, if take e x = h then P n s x else 0 := sum_congr rfl (fun x _ => by by_cases b : take e x = h <;> simp [b,m])
        _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun s _ => hpre k n e s h))
    (fun h => by simp only [hq]; convert! hpre k n e s h using 1)
  have mono s : Monotone (fun n => E n s) := fun k n e => sub_nonneg.mp (refineE k n e s).2.1
  have bounded s : BddAbove (Set.range (fun n => E n s)) := by
    refine ⟨1,?_⟩; rintro _ ⟨n,rfl⟩
    refine (sum_le_sum (g := m n) (fun x _ => ?_)).trans_eq (hm n).2
    have hl := (q n x).property.1 s
    have hu : (q n x).val s ≤ 1 := (single_le_sum (fun j _ => (q n x).property.1 j) (mem_univ s)).trans_eq (q n x).property.2
    exact mul_le_of_le_one_right (hm0 ..) (by nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)])
  have pick s : ∃ k, (⨆ n, E n s) - δ^2 < E k s :=
    exists_lt_of_lt_ciSup (sub_lt_self _ (sq_pos_of_pos hd))
  choose k hk using pick
  let K := univ.sup k
  refine ⟨K,q K,hq K,?_⟩
  intro T e s t a
  have he : E T s - E K s ≤ δ^2 := by
    have h1 := le_ciSup (bounded s) T
    have h2 := mono s (show k s ≤ K from le_sup (mem_univ s))
    linarith [hk s]
  have hf (x : Word Θ A T) : |freq x (t,a)| ≤ 1 := by
    have h0 : 0 ≤ freq x (t,a) := by unfold freq; positivity
    rw [abs_of_nonneg h0]
    by_cases hz : T = 0
    · subst T; simp [freq]
    · rw [freq,one_div,← div_eq_inv_mul,div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hz)]
      exact (sum_le_sum (g := fun _ => (1:ℝ)) (by intro i _; split_ifs <;> norm_num)).trans_eq (by simp)
  have hc := (refineE K T e s).2.2 (fun x => freq x (t,a)) hf δ hd
  change 2*δ * _ ≤ E T s - E K s + δ^2 at hc
  have eqh (h : Word Θ A K) : (∑ x, if take e x = h then m T x * ((q T x).val s - (q K h).val s) * freq x (t,a) else 0) =
      marked P h T s t a - (q K h).val s * ∑ j, marked P h T j t a := by
    have hh x : Hit h x ↔ take e x = h := ⟨fun ⟨_,he⟩ => he,fun he => ⟨e,he⟩⟩
    simp only [marked,hh]; rw [sum_comm,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro x _
    by_cases ex : take e x = h
    · simp only [ex,if_true,← sum_mul,mul_sub,hq,sub_mul,m]; ring
    · simp [ex]
  have hc' : 2*δ * (∑ h, |∑ x, if take e x = h then m T x * ((q T x).val s - (q K h).val s) * freq x (t,a) else 0|) ≤ E T s - E K s + δ^2 := by
    convert! hc using 1
    congr! 5

  rw [show (∑ h, |∑ x, if take e x = h then m T x * ((q T x).val s - (q K h).val s) * freq x (t,a) else 0|) = _ from sum_congr rfl (fun h _ => congrArg abs (eqh h))] at hc'
  apply le_of_mul_le_mul_left (a := 2*δ) _ (by positivity)
  exact hc'.trans (by nlinarith only [he])
