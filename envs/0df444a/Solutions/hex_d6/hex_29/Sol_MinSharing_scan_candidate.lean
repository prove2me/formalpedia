-- Prove2me | solution 1 for MinSharing.scan_candidate
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:28:01.416718+00:00
-- url     : https://prove2.me/submissions/d331e4bb-3995-40d6-8b72-07b3e819f52e

import Definitions.hex_fa.hex_43.Def_MinSharing_Candidate
import Definitions.hex_68.hex_8f.Def_MinSharing_PairCode
import Theorems.hex_76.hex_3c.Thm_MinSharing_scan_weights
import Theorems.hex_2b.hex_75.Thm_MinSharing_scan_fair_solver
import Theorems.hex_a0.hex_2c.Thm_MinSharing_lemma_2_3

set_option autoImplicit false
open MinSharing MinSharing.Scan MinSharing.PairCode CompetitiveChores.RichFamily
open scoped Classical
open Finset
namespace ScanCandidate
variable {X L : Type} {S : Source X L} {T : X → ℕ} {n : ℕ}

private theorem cong {a b : X → ℝ} (h : Can S T a) (e : ∀ x, a x = b x) :
    Can S T b := (funext e : a = b) ▸ h

private def Test (S : Source X L) (T : X → ℕ) (P : X → Prop) : Prop :=
  ∀ ⦃a b : X → ℝ⦄, Can S T a → Can S T b → Can S T (fun x => if P x then a x else b x)

variable {P Q : X → Prop} {a b : X → ℝ}

private theorem Test.eqv (h : Test S T P) (e : ∀ x, P x ↔ Q x) : Test S T Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

private theorem Test.neg (h : Test S T P) : Test S T (fun x => ¬P x) :=
  fun _ _ ha hb => cong (h hb ha) (by intro x; simp)

private theorem Test.both (h : Test S T P) (k : Test S T Q) :
    Test S T (fun x => P x ∧ Q x) :=
  fun _ _ ha hb => cong (h (k ha hb) hb) (by intro x; by_cases hp : P x <;> simp [hp])

private theorem Test.either (h : Test S T P) (k : Test S T Q) :
    Test S T (fun x => P x ∨ Q x) :=
  fun _ _ ha hb => cong (h ha (k ha hb)) (by intro x; by_cases hp : P x <;> simp [hp])

private theorem testConst (p : Prop) : Test S T (fun _ => p) := by
  intro a b ha hb
  by_cases h : p
  · simpa only [if_pos h] using ha
  · simpa only [if_neg h] using hb

private theorem testAll {I : Type} [Fintype I] {p : X → I → Prop}
    (h : ∀ i, Test S T (fun x => p x i)) : Test S T (fun x => ∀ i, p x i) := by
  suffices ∀ s : Finset I, Test S T (fun x => ∀ i ∈ s, p x i) from
    (this univ).eqv (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (testConst True).eqv (by simp)
  | @insert i s _ ih => exact ((h i).both ih).eqv (by simp)

private theorem leT (ha : Can S T a) (hb : Can S T b) :
    Test S T (fun x => a x ≤ b x) := by
  intro c d hc hd
  exact cong ((ha.sub hb).branch hc hd) (fun x => by simp)
private theorem ltT (ha : Can S T a) (hb : Can S T b) :
    Test S T (fun x => a x < b x) := (leT hb ha).neg.eqv (by simp)
private theorem eqT (ha : Can S T a) (hb : Can S T b) :
    Test S T (fun x => a x = b x) := ((leT ha hb).both (leT hb ha)).eqv
      (fun _ => le_antisymm_iff.symm)

private theorem csum {I : Type} [Fintype I] {a : X → I → ℝ}
    (h : ∀ i, Can S T (fun x => a x i)) : Can S T (fun x => ∑ i, a x i) := by
  suffices ∀ s : Finset I, Can S T (fun x => ∑ i ∈ s, a x i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact .const _
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

private theorem degreeCan {d : X → Candidate n} {j : ∀ x, Fin (d x).m}
    (h : ∀ i, Can S T (fun x => (d x).edge i (j x))) :
    Can S T (fun x => ((d x).degree (j x) : ℝ)) := by
  refine cong (csum (a := fun x i => (d x).edge i (j x)) h) ?_
  intro x
  simp [Candidate.edge,Candidate.degree]

private theorem priorStep (d : Candidate n) (j : Fin d.m) :
    (d.prior (j.val+1) : ℝ) = if 1 < (d.degree j : ℝ) then (d.prior j.val : ℝ) + 1
      else (d.prior j.val : ℝ) := by
  have e : univ.filter (fun o : Fin d.m => o.val < j.val+1 ∧ 1 < d.degree o) =
      if 1 < d.degree j then insert j (univ.filter (fun o => o.val < j.val ∧ 1 < d.degree o))
      else univ.filter (fun o => o.val < j.val ∧ 1 < d.degree o) := by
    split <;> ext o <;> simp only [mem_filter,mem_univ,true_and,mem_insert] <;>
      by_cases ho : o = j
    all_goals try subst o; simp_all
    all_goals
               have hne : o.val ≠ j.val := fun e => ho (Fin.ext e)
               simp only [ho,false_or,show (o.val < j.val+1) = (o.val < j.val) by
                 apply propext; omega]
  unfold Candidate.prior
  rw [e]
  by_cases h : 1 < d.degree j
  · rw [if_pos h, if_pos (by exact_mod_cast h : (1:ℝ) < d.degree j),
      card_insert_of_notMem (by simp)]
    simp
  · rw [if_neg h,if_neg (by exact_mod_cast h : ¬ (1:ℝ) < d.degree j)]

private theorem scanI {I : Type} [Fintype I] (N : X → ℕ) (u : X → ℕ → I → ℝ)
    (hn : Can S N (fun x => (N x : ℝ)))
    (hi : ∀ i, Can S (fun x => N x ^ 2) (fun x => u x 0 i))
    (hs : ∀ {K : Type} (R : Source (Frame N) K),
      (∀ y, R.mem y = S.mem y.1) →
      Can R (fun y => N y.1) (fun y => (y.2.val : ℝ)) →
      (∀ i, Can R (fun y => N y.1) (fun y => u y.1 y.2.val i)) →
      ∀ i, Can R (fun y => N y.1) (fun y => u y.1 (y.2.val+1) i)) :
    ∀ i, Can S (fun x => N x ^ 2) (fun x => u x (N x) i) := by
  let e := Fintype.equivFin I
  let v := fun x j k => u x j (e.symm k)
  have hn' : Can S (fun x => N x ^ 2) (fun x => (N x : ℝ)) :=
    hn.bound 1 (by intro x; nlinarith)
  have step := @hs _ (S.enter N v) (fun _ => rfl) (Can.par (S := S.enter N v) (Sum.inr none))
    (fun i => cong (Can.par (S := S.enter N v) (Sum.inr (some (e i)))) (by intro y; simp [Source.enter,v]))
  intro i
  refine cong ((Can.scan (U := N) v (e i) hn' (fun k => hi (e.symm k))
    (fun k => step (e.symm k))).bound 3 (by intro x; nlinarith)) ?_
  intro x
  simp [v]

private theorem canShift (ha : Can S T a) : Can S T (fun x => shift (a x)) := by
  have h := (Can.const 3).mul ha
  exact ltT h (.const 1) h (ltT h (.const 2) (h.sub (.const _)) (h.sub (.const _)))

private theorem testPermit {D : X → Candidate n} (p : Pair n)
    {t c : X → ℝ} {j : ∀ x, Fin (D x).m} (i : Fin n)
    (hv : ∀ i, Can S T (fun x => (D x).v i (j x)))
    (ht : Can S T t)
    (hu : Can S T (fun x => tail (D x).v p (t x) (c x) (j x).val)) :
    Test S T (fun x => permits (D x).v p (t x) (c x) i (j x)) := by
  have l := hv p.val.1
  have r := ht.mul (hv p.val.2)
  have d := (Can.const 3).mul hu
  have left := (ltT r l).either ((eqT l r).both ((ltT d (.const 1)).either (leT (.const 2) d)))
  have right := (ltT l r).either ((eqT l r).both (leT (.const 1) d))
  exact (((testConst (i ≠ p.val.1)).either left).both
    ((testConst (i ≠ p.val.2)).either right)).eqv
      (fun x => by simp only [permits]; tauto)

private theorem foldable (D : X → Candidate n) (t c : X → Pair n → ℝ)
    (hg : ∀ x i j, (D x).G i j ↔ ∀ p, permits (D x).v p (t x p) (c x p) i j)
    (hm : Can S (fun x => (D x).m) (fun x => ((D x).m : ℝ)))
    (mem : ∀ x (i : Fin n) (j : Fin (D x).m), S.mem x (2 + i.val * (D x).m + j.val) = (D x).v i j)
    (ht : ∀ p, Can S (fun x => (D x).m ^ 2) (fun x => t x p))
    (hc : ∀ p, Can S (fun x => (D x).m ^ 2) (fun x => c x p)) :
    ∀ {I : Type} [Fintype I] (u : X → ℕ → I → ℝ),
    (∀ i, Can S (fun x => (D x).m ^ 2) (fun x => u x 0 i)) →
    (∀ {Y K : Type} (Q : Source Y K) (U : Y → ℕ) (f : Y → X) (j : ∀ y, Fin (D (f y)).m),
      Can Q U (fun y => ((j y).val : ℝ)) →
      (∀ i, Can Q U (fun y => u (f y) (j y).val i)) →
      (∀ i, Can Q U (fun y => (D (f y)).v i (j y))) →
      (∀ i, Can Q U (fun y => (D (f y)).edge i (j y))) →
      Can Q U (fun y => ((D (f y)).prior (j y).val : ℝ)) →
      ∀ i, Can Q U (fun y => u (f y) ((j y).val+1) i)) →
    ∀ i, Can S (fun x => (D x).m ^ 2) (fun x => u x (D x).m i) := by
  intro I inst u init step
  let N := fun x => (D x).m
  let w := fun (x : X) (r : ℕ) => Sum.elim (u x r)
    (Sum.elim (t x) (Sum.elim
      (fun p => tail (D x).v p (t x p) (c x p) r)
      (fun b : Bool => if b then ((D x).prior r : ℝ) else (N x : ℝ))))
  have start : ∀ i, Can S (fun x => N x ^ 2) (fun x => w x 0 i) := by
    rintro (i|p|p|b)
    · exact init i
    · exact ht p
    · exact hc p
    · cases b
      · exact hm.bound 1 (by intro x; unfold N; nlinarith)
      · exact cong (.const 0) (by intro x; simp [w,Candidate.prior])
  suffices ∀ i, Can S (fun x => N x ^ 2) (fun x => w x (N x) i) from fun i => this (.inl i)
  apply scanI N w hm start
  intro K R hr hj old
  let U := fun y : Frame N => N y.1
  have size : Can R U (fun y => (N y.1 : ℝ)) := old (.inr (.inr (.inr false)))
  have val (i : Fin n) : Can R U (fun y => (D y.1).v i y.2) := by
    let idx := fun y : Frame N => 2+i.val*N y.1+y.2.val
    have ix : Can R (fun y => (n+3)*(U y+1)) (fun y => (idx y : ℝ)) := by
      apply Can.bound (T := U) _ 1 (by intro y; nlinarith)
      exact cong (((Can.const 2).add ((Can.const (i.val:ℝ)).mul size)).add hj)
        (fun y => by simp [idx])
    have cost : ∀ y, idx y ≤ (n+3)*(U y+1) := by
      intro y
      unfold idx U
      nlinarith [i.isLt,y.2.isLt]
    exact cong ((ix.read cost).bound (n+3) (by intro; exact le_rfl))
      (fun y => by rw [hr]; exact mem y.1 i y.2)
  have th (p) : Can R U (fun y => t y.1 p) := old (.inr (.inl p))
  have tl (p) : Can R U (fun y => tail (D y.1).v p (t y.1 p) (c y.1 p) y.2.val) :=
    old (.inr (.inr (.inl p)))
  have pr : Can R U (fun y => ((D y.1).prior y.2.val : ℝ)) := old (.inr (.inr (.inr true)))
  have edge (i) : Can R U (fun y => (D y.1).edge i y.2) := by
    have H := testAll (p := fun (y : Frame N) p =>
        permits (D y.1).v p (t y.1 p) (c y.1 p) i y.2)
      (fun p => testPermit (D := fun y => D y.1) (j := fun y => y.2)
        (c := fun y => c y.1 p) p i val (th p) (tl p))
    exact H.eqv (Q := fun y => (D y.1).G i y.2) (fun y => (hg _ _ _).symm)
      (.const 1) (.const 0)
  rintro (i|p|p|b)
  · exact step R U (fun y => y.1) (fun y => y.2) hj (fun i => old (.inl i)) val edge pr i
  · exact th p
  · refine cong (eqT (val p.val.1) ((th p).mul (val p.val.2)) (canShift (tl p)) (tl p)) ?_
    intro y
    simp [w,tail,show y.2.val < (D y.1).m from y.2.isLt]
  · cases b
    · exact size
    · have deg := degreeCan (X := Frame N) (d := fun y => D y.1) (j := fun y => y.2) edge
      exact cong (ltT (.const 1) deg (pr.add (.const 1)) pr) (fun y => (priorStep _ _).symm)

private theorem readable (D : X → Candidate n) (t c : X → Pair n → ℝ)
    (hg : ∀ x i j, (D x).G i j ↔ ∀ p, permits (D x).v p (t x p) (c x p) i j)
    (hm : Can S (fun x => (D x).m) (fun x => ((D x).m : ℝ)))
    (mem : ∀ x (i : Fin n) (j : Fin (D x).m), S.mem x (2 + i.val * (D x).m + j.val) = (D x).v i j)
    (ht : ∀ p, Can S (fun x => (D x).m ^ 2) (fun x => t x p))
    (hc : ∀ p, Can S (fun x => (D x).m ^ 2) (fun x => c x p)) :
    Candidate.Readable S (fun x => (D x).m ^ 2) D := by
  have fold := @foldable _ _ S n D t c hg hm mem ht hc
  refine ⟨@fold,?_⟩
  intro j hj
  have query (i : Fin n) :
      Can S (fun x => (D x).m ^ 2) (fun x => (D x).edge i (j x)) ∧
      Can S (fun x => (D x).m ^ 2) (fun x => ((D x).prior (j x).val : ℝ)) := by
    let u := fun x (r : ℕ) (k : Option Bool) => match k with
      | none => ((j x).val : ℝ)
      | some b => if (j x).val < r then
          (if b then (D x).edge i (j x) else ((D x).prior (j x).val : ℝ)) else 0
    have run : ∀ k, Can S (fun x => (D x).m ^ 2) (fun x => u x (D x).m k) := by
      refine fold u ?_ ?_
      · rintro (_|b)
        · exact hj
        · exact cong (.const 0) (by intro x; simp [u])
      · intro Y K R U f o ho old val edge pr
        rintro (_|b)
        · exact old none
        · have hsel : Can R U (fun y => if b then (D (f y)).edge i (o y)
              else ((D (f y)).prior (o y).val : ℝ)) := by
            cases b
            · exact pr
            · exact edge i
          refine cong (eqT (old none) ho hsel (old (some b))) ?_
          intro y
          by_cases he : j (f y) = o y
          · simp [u, he]
          · have ne : (j (f y)).val ≠ (o y).val := fun h => he (Fin.ext h)
            have hiff : (j (f y)).val < (o y).val+1 ↔ (j (f y)).val < (o y).val := by omega
            simp [u,ne,hiff]
    exact ⟨cong (run (some true)) (by intro x; simp [u]),cong (run (some false))
      (by intro x; simp [u])⟩
  refine ⟨fun i => (query i).1, ?_⟩
  by_cases hn : n = 0
  · subst n
    exact cong (.const 0) (by intro x; simp [Candidate.prior,Candidate.degree])
  exact (query ⟨0,by omega⟩).2

private theorem degreeSum (D : X → Candidate n) (hr : Candidate.Readable S T D)
    (f : ℕ → ℝ)
    (hf : ∀ {Y K : Type} (R : Source Y K) (U : Y → ℕ) (g : Y → ℕ),
      Can R U (fun y => (g y : ℝ)) → Can R U (fun y => f (g y))) :
    Can S T (fun x => ∑ j, f ((D x).degree j)) := by
  let u := fun (x : X) (r : ℕ) (_ : Unit) =>
    ∑ i : Fin (D x).m, if i.val < r then f ((D x).degree i) else 0
  refine cong (hr.fold u (fun _ => cong (.const 0) (by intro x; simp [u])) ?_ ()) ?_
  · intro Y K R U g j _ old _ edge _ _
    have h := degreeCan (X := Y) (d := fun y => D (g y)) (j := j) edge
    refine cong ((old ()).add (hf R U _ h)) ?_
    intro y
    let o := j y
    have e : f ((D (g y)).degree o) =
        ∑ i : Fin (D (g y)).m, if i = o then f ((D (g y)).degree i) else 0 := by simp
    unfold u
    conv => lhs; rhs; rw [e]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases he : i = o
    · subst i; simp [o]
    · have ne : i.val ≠ (j y).val := fun h => he (Fin.ext h)
      simp [he, show i.val < (j y).val + 1 ↔ i.val < (j y).val by omega]
  · intro x
    simp [u]

private theorem sharesCan (D : X → Candidate n) (hr : Candidate.Readable S T D) :
    Can S T (fun x => ((D x).shares : ℝ)) := by
  simp only [Candidate.shares,Nat.cast_sum]
  refine degreeSum D hr (fun k => ((k-1 : ℕ) : ℝ)) ?_
  intro Y K R U g hg
  refine cong (leT (.const 1) hg (hg.sub (.const 1)) (.const 0)) ?_
  intro y
  by_cases h : 1 ≤ g y
  · simp [Nat.cast_sub h,show (1:ℝ) ≤ g y by exact_mod_cast h]
  · simp [show g y = 0 by omega]

private theorem validTest (D : X → Candidate n) (hr : Candidate.Readable S T D) (b : ℕ) :
    Test S T (fun x => (D x).valid b) := by
  have hz := degreeSum D hr (fun k => if 0 < (k:ℝ) then 0 else 1)
    (fun _ _ _ hg => ltT (.const 0) hg (.const 0) (.const 1))
  refine ((eqT hz (.const 0)).both (leT (sharesCan D hr) (.const b))).eqv ?_
  intro x
  simp only [Candidate.valid,Nat.cast_le,Nat.cast_pos]
  rw [sum_eq_zero_iff_of_nonneg (by intro i _; split <;> norm_num)]
  simp [Nat.pos_iff_ne_zero]

private theorem counts (d : Candidate n) (y : Fin n → Fin d.m → ℝ)
    (e : ∀ i j, 0 < y i j ↔ d.G i j) : d.shares = numSharings y := by
  unfold Candidate.shares numSharings Candidate.degree
  refine sum_congr rfl fun j _ => ?_
  have h : univ.filter (fun i => d.G i j) = univ.filter (fun i => 0 < y i j) := by
    ext i; simp [e]
  rw [h]

private theorem witness (d : Candidate n) (hv : ∀ j, 0 < d.degree j)
    (hw : d.weights) :
    ∃ y, IsParetoOptimal d.v y ∧ ∀ i j, 0 < y i j ↔ d.G i j := by
  let y := fun i j => if d.G i j then ((d.degree j : ℝ))⁻¹ else 0
  have he (i j) : 0 < y i j ↔ d.G i j := by
    by_cases h : d.G i j <;> simp [y,h,hv j]
  have hf : IsFeasible y := by
    constructor
    · intro i j
      dsimp [y]
      split <;> positivity
    · intro j
      have hpos : (d.degree j : ℝ) ≠ 0 := by exact_mod_cast (hv j).ne'
      unfold y
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_inv_cancel₀ hpos
  obtain ⟨w,hp,hm⟩ := hw
  exact ⟨y,(lemma_2_3 _ _ hf).mpr ⟨w,hp,fun i l j h => hm i l j ((he i j).mp h)⟩, he⟩

end ScanCandidate
open ScanCandidate

theorem solution (n : ℕ) (hn : 2 ≤ n) (F : Fairness) (b : ℕ) :
    ∃ (score : Candidate n → ℕ) (z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ),
      (∀ d, score d ≤ b → score d = d.shares ∧ d.fair F (z d) ∧
        ∃ y, IsParetoOptimal d.v y ∧ numSharings y = d.shares ∧
          consumptionGraph (z d) ⊆ consumptionGraph y) ∧
      (∀ (d : Candidate n) y u, IsParetoOptimal d.v y → numSharings y ≤ b →
        (∀ i j, 0 < y i j ↔ d.G i j) → IsFeasible u → IsFair F d.v u →
        consumptionGraph u ⊆ consumptionGraph y → score d = numSharings y) ∧
      ∀ {X L : Type} (S : Source X L) (D : X → Candidate n)
        (t c : X → Pair n → ℝ),
        (∀ x i j, (D x).G i j ↔ ∀ p, permits (D x).v p (t x p) (c x p) i j) →
        Can S (fun x => (D x).m) (fun x => ((D x).m : ℝ)) →
        (∀ x (i : Fin n) (j : Fin (D x).m), S.mem x (2 + i.val * (D x).m + j.val) = (D x).v i j) →
        (∀ p, Can S (fun x => (D x).m ^ 2) (fun x => t x p)) →
        (∀ p, Can S (fun x => (D x).m ^ 2) (fun x => c x p)) →
        Can S (fun x => (D x).m ^ 2) (fun x => (score (D x) : ℝ)) ∧
        ∀ (i : Fin n) (j : ∀ x, Fin (D x).m),
          Can S (fun x => (D x).m ^ 2) (fun x => ((j x).val : ℝ)) →
          Can S (fun x => (D x).m ^ 2) (fun x => z (D x) i (j x)) := by
  obtain ⟨w,hw,cw⟩ := scan_weights n hn
  obtain ⟨ok,z,hz,cz⟩ := scan_fair_solver n hn F b
  let score := fun d : Candidate n =>
    if d.valid b ∧ 0 < w d ∧ 0 < ok d then d.shares else b + 1
  refine ⟨score,z,?_,?_,?_⟩
  · intro d hs
    have pass : d.valid b ∧ 0 < w d ∧ 0 < ok d := by
      by_contra h
      simp [score,h] at hs
    obtain ⟨y,hy,he⟩ := witness d pass.1.1 ((hw d).mp pass.2.1)
    have h := (hz d pass.1).2 pass.2.2
    refine ⟨if_pos pass, h, y, hy, (counts d y he).symm, ?_⟩
    rintro ⟨i,j⟩ hi
    exact mem_filter.mpr ⟨mem_univ _, (he i j).mpr (h.2.2 i j (mem_filter.mp hi).2)⟩
  · intro d y u hy hb he hu hf hsub
    have hct := counts d y he
    have hv : d.valid b := by
      refine ⟨fun j => ?_,hct.trans_le hb⟩
      apply card_pos.mpr
      by_contra h
      have none (i) : y i j = 0 := le_antisymm
        (le_of_not_gt fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,(he i j).mp hi⟩⟩)
        (hy.1.1 i j)
      simpa [none] using hy.1.2 j
    have hp : 0 < w d := by
      obtain ⟨a,ha,hm⟩ := (lemma_2_3 _ _ hy.1).mp hy
      exact (hw d).mpr ⟨a,ha,fun i l j h => hm i l j ((he i j).mpr h)⟩
    have hs : 0 < ok d := by
      refine (hz d hv).1.mpr ⟨u,hu,hf,?_⟩
      intro i j h
      exact (he i j).mp (mem_filter.mp (hsub (show (i,j) ∈ consumptionGraph u from
        mem_filter.mpr ⟨mem_univ _,h⟩))).2
    exact (if_pos (t := d.shares) (e := b+1) (show d.valid b ∧ 0 < w d ∧ 0 < ok d from
      ⟨hv,hp,hs⟩)).trans hct
  · intro X L S D t c hg hm mem ht hc
    have hr := readable D t c hg hm mem ht hc
    obtain ⟨co,cout⟩ := cz S _ D hr
    refine ⟨?_,cout⟩
    have htest := (validTest D hr b).both ((ltT (.const 0) (cw S _ D hr)).both
      (ltT (.const 0) co))
    exact cong (htest (sharesCan D hr) (.const ((b+1 : ℕ) : ℝ))) (by intro x; simp [score])
