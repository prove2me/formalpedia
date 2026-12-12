-- Prove2me | solution 1 for MinSharing.bounded_support_search
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:28:55.263967+00:00
-- url     : https://prove2.me/submissions/9f9491f6-f6ab-4f8f-89dd-eef3f13fc213

import Mathlib
import Definitions.hex_9a.hex_a9.Def_MinSharing_RAMInterface
import Theorems.hex_69.hex_fa.Thm_MinSharing_scan_compiles
import Theorems.hex_d6.hex_29.Thm_MinSharing_scan_candidate
import Theorems.hex_13.hex_55.Thm_MinSharing_pairCode_cover

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MinSharing MinSharing.Scan MinSharing.PairCode SmaleNinth CompetitiveChores.RichFamily
namespace SupportSearch

variable {n m : ℕ} {X L : Type} {S : Source X L} {T U : X → ℕ}
variable {I : Type} [Fintype I]

def step (i : I) (k : ℕ) (u v : I → ℝ) : I → ℝ :=
  if (k:ℝ) ≤ 0 then v else if v i - u i ≤ 0 then v else u

def prefixBest (i : I) (v : Fin m → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 0
  | k+1 => if h : k < m then step i k (prefixBest i v k) (v ⟨k,h⟩) else fun _ => 0

def best (i : I) (v : Fin m → I → ℝ) := prefixBest i v m

theorem best_spec (i : I) (v : Fin m → I → ℝ) (hm : 0 < m) :
    (∃ j, best i v = v j) ∧ ∀ j, best i v i ≤ v j i := by
  suffices ∀ k, 0 < k → k ≤ m → (∃ j, prefixBest i v k = v j) ∧
      ∀ j : Fin m, j.val < k → prefixBest i v k i ≤ v j i by
    exact ⟨(this m hm le_rfl).1,fun j => (this m hm le_rfl).2 j j.isLt⟩
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ hk
    have hl : k < m := hk
    rw [prefixBest,dif_pos hl,step]
    by_cases h : k = 0
    · subst k
      simp only [Nat.cast_zero,le_refl,if_true]
      refine ⟨⟨_,rfl⟩,fun j hj => ?_⟩
      have e : j = ⟨0,hl⟩ := Fin.ext (by simp; omega)
      rw [e]
    obtain ⟨⟨j,hj⟩,hs⟩ := ih (by omega) hl.le
    rw [if_neg (show ¬(k:ℝ) ≤ 0 by exact not_le.mpr (by positivity))]
    split
    · next hle =>
      refine ⟨⟨_,rfl⟩,fun l he => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with h'|h'
      · exact (sub_nonpos.mp hle).trans (hs l h')
      · rw [show l = ⟨k,hl⟩ from Fin.ext h']
    · next hle =>
      refine ⟨⟨j,hj⟩,fun l he => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with h'|h'
      · exact hs l h'
      · rw [show l = ⟨k,hl⟩ from Fin.ext h']
        exact le_of_not_ge (fun h' => hle (sub_nonpos.mpr h'))

theorem liftCan {N : X → ℕ} {d : ℕ} {u : X → ℕ → Fin d → ℝ} {a : X → ℝ}
    (h : Can S T a) : Can (S.enter N u) (fun y => T y.1) (fun y => a y.1) :=
  h.pull Sigma.fst Sum.inl (fun _ => rfl) (fun _ _ => rfl)

theorem narrow {a : X → ℝ} (h : Can S T a) (le : ∀ x, T x ≤ U x) :
    Can S U a := h.bound 1 fun x => by simpa using (le x).trans (Nat.le_succ _)

theorem bestCan {N : X → ℕ} (i : I) (v : ∀ x : X, Fin (N x) → I → ℝ)
    (hn : Can S T (fun x => (N x : ℝ)))
    (hv : ∀ {d : ℕ} (u : X → ℕ → Fin d → ℝ) (l : I),
      Can (S.enter N u) (fun x => U x.1) (fun x => v x.1 x.2 l)) (l : I) :
    Can S (fun x => T x + N x * (U x + 1)) (fun x => best i (v x) l) := by
  let e := Fintype.equivFin I
  let u := fun x k j => prefixBest i (v x) k (e.symm j)
  have hinit : ∀ j, Can S T (fun x => u x 0 j) := fun _ => Can.const 0
  have hnext : ∀ j, Can (S.enter N u) (fun x => U x.1)
      (fun x => u x.1 (x.2.val+1) j) := by
    intro j
    have curr (q : I) : Can (S.enter N u) (fun x => U x.1)
        (fun x => prefixBest i (v x.1) x.2.val q) := by
      have h := Can.par (S := S.enter N u) (T := fun x => U x.1) (.inr (some (e q)))
      simpa [Source.enter,u] using h
    have index : Can (S.enter N u) (fun x => U x.1) (fun x => (x.2.val : ℝ)) :=
      Can.par (S := S.enter N u) (.inr none)
    have h := index.branch (hv u (e.symm j))
      (((hv u i).sub (curr i)).branch (hv u (e.symm j)) (curr (e.symm j)))
    convert h using 1
    funext x
    simp [u,prefixBest,x.2.isLt,step,ite_apply]
  simpa [u,best] using Can.scan (U := U) u (e l) hn hinit hnext

structure Input (n : ℕ) where
  m : ℕ
  hm : 1 ≤ m
  v : Fin n → Fin m → ℝ

abbrev Slot (n : ℕ) := Option (Bool × Pair n)
abbrev Data (n : ℕ) := Slot n → ℝ

namespace Input

def h (x : Input n) := sSup {k : ℕ | ∃ i j : Fin n, i ≠ j ∧ ∃ r : ℝ, 0 < r ∧
       proportionalCount x.v i j r = k}

def cap (x : Input n) : ℕ := 3 ^ x.h
def cost (x : Input n) (r : ℕ) := (x.m * x.cap)^r * x.m^2

theorem cost_ge (x : Input n) (r : ℕ) : x.m^2 ≤ x.cost r := by
  have hm := x.hm
  exact Nat.le_mul_of_pos_left _ (by unfold cap; positivity)

theorem count_le (x : Input n) (p : Pair n) (a : Fin x.m) :
    count x.v p a ≤ x.cap := by
  apply Nat.pow_le_pow_right (by decide : 0 < 3)
  apply le_csSup
  · refine ⟨x.m,?_⟩
    rintro k ⟨i,j,_,r,_,rfl⟩
    simpa [proportionalCount] using Finset.card_filter_le (Finset.univ : Finset (Fin x.m))
      (fun o => x.v i o = r * x.v j o)
  · refine ⟨p.val.1,p.val.2,p.property.ne,threshold x.v p a,?_,rfl⟩
    unfold threshold
    dsimp
    split <;> first | assumption | norm_num

def cand (x : Input n) (u : Data n) : Candidate n :=
  ⟨x.m, x.v, fun i j => ∀ p, permits x.v p (u (some (true,p))) (u (some (false,p))) i j⟩

def set (x : Input n) (u : Data n) (p : Pair n) (a : Fin x.m)
    (k : Fin (count x.v p a)) : Data n
  | none => 0
  | some (true,q) => if q = p then threshold x.v p a else u (some (true,q))
  | some (false,q) => if q = p then (k.val : ℝ) / count x.v p a else u (some (false,q))

def leaf (x : Input n) (s : Candidate n → ℕ) (u : Data n) : Data n :=
  fun i => if i = none then (s (x.cand u) : ℝ) else u i

def search (x : Input n) (s : Candidate n → ℕ) : List (Pair n) → Data n → Data n
  | [], u => x.leaf s u
  | p::ps, u => best none fun a : Fin x.m =>
      best none fun k : Fin (count x.v p a) => search x s ps (x.set u p a k)

variable (x : Input n) (s : Candidate n → ℕ)

theorem search_value (ps : List (Pair n)) (u : Data n) :
    x.search s ps u none = ↑(s (x.cand (x.search s ps u))) := by
  induction ps generalizing u with
  | nil =>
    rw [search]
    have he : x.cand (x.leaf s u) = x.cand u := by simp [cand,leaf]
    rw [he]; simp [leaf]
  | cons p ps ih =>
    rw [search]
    obtain ⟨a,ha⟩ := (best_spec none (fun a : Fin x.m =>
      best none fun k : Fin (count x.v p a) => x.search s ps (x.set u p a k)) x.hm).1
    obtain ⟨k,hk⟩ := (best_spec none (fun k : Fin (count x.v p a) =>
      x.search s ps (x.set u p a k)) (by unfold count; positivity)).1
    rw [ha,hk,ih]

theorem search_le (ps : List (Pair n)) (u : Data n) (a : Pair n → Fin x.m)
    (k : ∀ p, Fin (count x.v p (a p)))
    (agree : ∀ q, q ∉ ps → u (some (true,q)) = threshold x.v q (a q) ∧
       u (some (false,q)) = ((k q).val:ℝ) / count x.v q (a q)) :
    x.search s ps u none ≤ (s ⟨x.m,x.v,allows x.v a (fun q =>
      ((k q).val:ℝ) / count x.v q (a q))⟩ : ℝ) := by
  induction ps generalizing u with
  | nil =>
    have he : x.cand u = ⟨x.m,x.v,allows x.v a (fun q =>
      ((k q).val:ℝ) / count x.v q (a q))⟩ := by
      unfold cand allows
      congr 1
      funext i j
      apply propext; apply forall_congr'
      intro p
      rw [(agree p (by simp)).1, (agree p (by simp)).2]
    simp [search,leaf,he]
  | cons p ps ih =>
    rw [search]
    refine le_trans ((best_spec none (fun a : Fin x.m =>
      best none fun l : Fin (count x.v p a) => x.search s ps (x.set u p a l)) x.hm).2 (a p)) ?_
    refine le_trans ((best_spec none (fun l : Fin (count x.v p (a p)) =>
      x.search s ps (x.set u p (a p) l)) (by unfold count; positivity)).2 (k p)) ?_
    apply ih
    intro q hq
    by_cases h : q = p
    · subst q; simp [set]
    · simpa [set,h] using agree q (by simp [h,hq])
end Input

theorem pair_card (n : ℕ) : Fintype.card (Pair n) = n * (n-1) / 2 := by
  let e : Pair n ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun p => ⟨p.val.2, ⟨p.val.1.val,p.property⟩⟩
      invFun := fun p => ⟨(⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1),p.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma,← Finset.sum_range_id,← Fin.sum_univ_eq_sum_range]
  simp

structure Reads (S : Source X L) (f : X → Input n) : Prop where
  size : Can S (fun x => (f x).m) (fun x => ((f x).m : ℝ))
  val : ∀ x (i : Fin n) (j : Fin (f x).m), S.mem x (2 + i.val * (f x).m + j.val) = (f x).v i j

variable {f : X → Input n}

theorem Reads.enter {N : X → ℕ} {d : ℕ} {u : X → ℕ → Fin d → ℝ}
    (r : Reads S f) : Reads (S.enter N u) (fun y => f y.1) :=
  ⟨liftCan r.size, fun y => r.val y.1⟩

theorem Reads.get (r : Reads S f) (i : Fin n) (j : ∀ x, Fin (f x).m)
    (hj : Can S (fun x => (f x).m) (fun x => ((j x).val : ℝ))) :
    Can S (fun x => (f x).m) (fun x => (f x).v i (j x)) := by
  let k x := 2 + i.val * (f x).m + (j x).val
  have hc : Can S (fun x => (f x).m) (fun x => (k x : ℝ)) := by
    simp only [k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact ((Can.const 2).add ((Can.const _).mul r.size)).add hj
  let B := fun x => (f x).m + k x
  have h := Can.read (j := k) (narrow (U := B) hc (fun _ => Nat.le_add_right _ _))
    (fun _ => Nat.le_add_left _ _)
  have h' := h.bound (U := fun x => (f x).m) (i.val + 4) (by
    intro x
    unfold B k
    have he := (j x).isLt
    nlinarith)
  simpa only [k,r.val] using h'

theorem Reads.thr (r : Reads S f) (p : Pair n) (a : ∀ x, Fin (f x).m)
    (ha : Can S (fun x => (f x).m) (fun x => ((a x).val : ℝ))) :
    Can S (fun x => (f x).m) (fun x => threshold (f x).v p (a x)) := by
  have q := (r.get p.val.1 a ha).div (r.get p.val.2 a ha)
  simpa only [threshold,← not_le,ite_not] using q.branch (Can.const 1) q

theorem sq (m : ℕ) : m ≤ m^2 := by nlinarith

theorem Reads.num (r : Reads S f) (p : Pair n) (a : ∀ x, Fin (f x).m)
    (ha : Can S (fun x => (f x).m) (fun x => ((a x).val : ℝ))) :
    Can S (fun x => (f x).m ^ 2) (fun x => (count (f x).v p (a x) : ℝ)) := by
  let B := fun x (o : Fin (f x).m) =>
    (f x).v p.val.1 o = threshold (f x).v p (a x) * (f x).v p.val.2 o
  let E := fun x k => (Finset.univ.filter fun o : Fin (f x).m => o.val < k ∧ B x o)
  let u := fun x k (_ : Fin 1) => (3:ℝ) ^ (E x k).card
  let R := S.enter (fun x => (f x).m) u
  let M := fun y : Frame (fun x => (f x).m) => (f y.1).m
  have init (j : Fin 1) : Can S (fun x => (f x).m) (fun x => u x 0 j) := by
    simp [u,E]; exact Can.const 1
  have next (j : Fin 1) : Can R M (fun y => u y.1 (y.2.val+1) j) := by
    have idx : Can R M (fun y => (y.2.val:ℝ)) := Can.par (S := R) (Sum.inr none)
    have A := (r.enter (N := fun x => (f x).m) (u:=u)).get p.val.1 (fun y => y.2) idx
    have C := (liftCan (N := fun x => (f x).m) (u:=u) (r.thr p a ha)).mul
      ((r.enter (N := fun x => (f x).m) (u:=u)).get p.val.2 (fun y => y.2) idx)
    have W : Can R M (fun y => u y.1 y.2.val j) := Can.par (S := R) (Sum.inr (some j))
    have H := (A.sub C).branch ((C.sub A).branch (W.mul (Can.const 3)) W) W
    convert H using 1
    funext y
    dsimp
    simp only [sub_nonpos]
    by_cases h : B y.1 y.2
    · have eq : E y.1 (y.2.val+1) = insert y.2 (E y.1 y.2.val) := by
        ext o
        simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        by_cases he : o = y.2
        · subst o; simp [h]
        · have := Fin.val_ne_of_ne he
          rw [or_iff_right he,show (o.val < y.2.val + 1) = (o.val < y.2.val) by
            apply propext; omega]
      have hn : y.2 ∉ E y.1 y.2.val := by simp [E]
      unfold B at h
      simp only [u,eq,Finset.card_insert_of_notMem hn,pow_succ,h,le_refl,if_true]
    · have eq : E y.1 (y.2.val+1) = E y.1 y.2.val := by
        ext o
        simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases he : o = y.2
        · subst o; simp [h]
        · have := Fin.val_ne_of_ne he
          rw [show (o.val < y.2.val + 1) = (o.val < y.2.val) by apply propext; omega]
      unfold B at h
      simp only [u,eq]
      split_ifs <;> first | rfl | exact False.elim (h (le_antisymm (by assumption) (by assumption)))
  have H := Can.scan (U := fun x => (f x).m) u 0 r.size init next
  have H' := H.bound (U := fun x => (f x).m ^ 2) 3 (by intro x; nlinarith)
  simpa [u,E,B,count,proportionalCount] using H'

def Eval (s : Candidate n → ℕ) (z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ) : Prop :=
   ∀ {X L : Type} (S : Source X L) (f : X → Input n) (u : X → Data n), Reads S f →
    (∀ i, Can S (fun x => (f x).m^2) (fun x => u x i)) →
    Can S (fun x => (f x).m^2) (fun x => (s ((f x).cand (u x)) : ℝ)) ∧
    ∀ (i : Fin n) (j : ∀ x, Fin (f x).m),
      Can S (fun x => (f x).m^2) (fun x => ((j x).val : ℝ)) →
      Can S (fun x => (f x).m^2) (fun x => z ((f x).cand (u x)) i (j x))

theorem bound_inner (x : Input n) (p : Pair n) (a : Fin x.m) (r : ℕ) :
    x.m^2 + count x.v p a * (x.cost r + 1) ≤ 3 * (x.cap * x.cost r + 1) := by
  have h0 := x.cost_ge r
  have h1 : 1 ≤ x.cap := by unfold Input.cap; exact Nat.one_le_pow _ _ (by decide)
  have h2 := x.count_le p a
  have h3 := x.hm
  have h4 : 1 ≤ x.cost r := by nlinarith
  nlinarith [Nat.mul_le_mul_right (x.cost r + 1) h2, Nat.mul_le_mul_right (x.cost r) h1,
    Nat.mul_le_mul_left x.cap h4]

theorem bound_outer (x : Input n) (r : ℕ) :
    x.m + x.m * (x.cap * x.cost r + 1) ≤ 3 * (x.cost (r+1) + 1) := by
  have h0 := x.cost_ge r
  have h1 : 1 ≤ x.cap := by unfold Input.cap; exact Nat.one_le_pow _ _ (by decide)
  have h3 := x.hm
  have h4 : 1 ≤ x.cap * x.cost r := Nat.mul_pos h1 (by nlinarith)
  rw [show x.cost (r+1) = x.m * (x.cap * x.cost r) by unfold Input.cost; ring]
  nlinarith [Nat.mul_le_mul_left x.m h4]

theorem searchCan {s : Candidate n → ℕ} {z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ}
    (ev : Eval s z) (ps : List (Pair n)) (r : Reads S f) (u : X → Data n)
    (hu : ∀ i, Can S (fun x => (f x).m^2) (fun x => u x i)) (i : Slot n) :
    Can S (fun x => (f x).cost ps.length) (fun x => (f x).search s ps (u x) i) := by
  induction ps generalizing X L i with
  | nil =>
    have h := (ev S f u r hu).1
    by_cases he : i = none
    · simpa [Input.search,Input.leaf,Input.cost,he] using h
    · simpa [Input.search,Input.leaf,Input.cost,he] using hu i
  | cons p ps ih =>
    let M := fun x => (f x).m
    let F := fun y : Frame M => f y.1
    let N := fun y : Frame M => count (F y).v p y.2
    let V := fun y : Frame M => (F y).cap * (F y).cost ps.length
    let B := fun y : Frame M => fun k : Fin (N y) =>
      (F y).search s ps ((F y).set (u y.1) p y.2 k)
    have inner : ∀ {d : ℕ} (w : X → ℕ → Fin d → ℝ) (l : Slot n),
        Can (S.enter M w) V (fun y => best none (B y) l) := by
      intro d w l
      let R := S.enter M w
      have rr : Reads R F := r.enter
      have idx : Can R (fun y => (F y).m) (fun y => (y.2.val:ℝ)) := Can.par (S := R) (Sum.inr none)
      have hT := rr.thr p (fun y => y.2) idx
      have hN : Can R (fun y => (F y).m^2) (fun y => (N y:ℝ)) :=
        rr.num p (fun y => y.2) idx
      apply Can.bound (T := fun y => (F y).m^2 + N y * ((F y).cost ps.length + 1))
        (k := 3) _ (fun y => bound_inner (F y) p y.2 ps.length)
      apply bestCan (U := fun y => (F y).cost ps.length) none B hN
      intro e w' j
      let G := fun y : Frame N => F y.1
      let U := fun y : Frame N => (G y).set (u y.1.1) p y.1.2 y.2
      let Q := R.enter N w'
      have rg : Reads Q G := rr.enter
      apply ih rg U _ j
      rintro (_ | ⟨b,q⟩)
      · exact Can.const 0
      by_cases eq : q = p
      · subst q
        cases b
        · have hk : Can Q (fun y => (G y).m^2) (fun y => (y.2.val:ℝ)) :=
            Can.par (S := Q) (Sum.inr none)
          simpa only [U,Input.set,if_true] using hk.div (liftCan (N:=N) (u:=w') hN)
        · have hT' := narrow (U := fun y => (F y).m^2) hT (fun y => sq _)
          simpa only [U,Input.set,if_true] using liftCan (N:=N) (u:=w') hT'
      · have h := liftCan (N:=N) (u:=w') (liftCan (N:=M) (u:=w) (hu (some (b,q))))
        cases b <;> simpa only [U,Input.set,if_neg eq] using h
    have h := bestCan (U := fun x => (f x).cap * (f x).cost ps.length) none
      (fun x a => best none (B ⟨x,a⟩)) r.size (@inner) i
    simpa only [Input.search,List.length_cons,B,F] using
      h.bound (U := fun x => (f x).cost (ps.length+1)) 3 (fun x => bound_outer (f x) ps.length)

def src (n : ℕ) : Source (Input n) Empty where
  mem x j := instanceMem x.v j
  par _ := Empty.elim

theorem addr {n m : ℕ} {i l : Fin n} {j q : Fin m}
    (h : i.val * m + j.val = l.val * m + q.val) : i = l ∧ j = q := by
  have same : i.val = l.val := by
    rcases lt_trichotomy i.val l.val with a|a|a
    · have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at this
      omega
    · exact a
    · have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at this
      omega
  rw [same] at h
  exact ⟨Fin.ext same,Fin.ext (by omega)⟩

theorem srcReads (n : ℕ) : Reads (src n) id := by
  constructor
  · have eq (x : Input n) : (src n).mem x 1 = x.m := by
      have h (i : Fin n) (j : Fin x.m) : (1:ℤ) ≠ vCell x.m i j := by
        unfold vCell
        have : 0 ≤ (i.val:ℤ) * x.m := by positivity
        omega
      simp [src,instanceMem,h]
    have hh := Can.read (j := fun x : Input n => 1) (S := src n)
      (T := fun x => x.m) (by simpa using
        (Can.const (S := src n) (T := fun x => x.m) 1)) (fun x => x.hm)
    simpa only [eq,id_eq] using hh
  · intro x i j
    change instanceMem x.v ((2 + i.val * x.m + j.val : ℕ) : ℤ) = x.v i j
    have hp : 0 ≤ (i.val : ℤ) * x.m := by positivity
    have h (l : Fin n) (q : Fin x.m) :
        (2:ℤ) + i.val * (x.m:ℤ) + j.val = vCell x.m l q ↔ l = i ∧ q = j := by
      constructor
      · intro he
        unfold vCell at he
        apply addr
        exact_mod_cast (show (l.val : ℤ)*x.m+q.val = i.val*(x.m:ℤ)+j.val by omega)
      · rintro ⟨rfl,rfl⟩; rfl
    simp only [instanceMem,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg
      (show (2:ℤ)+i.val*(x.m:ℤ)+j.val ≠ 0 by omega),if_neg
      (show (2:ℤ)+i.val*(x.m:ℤ)+j.val ≠ 1 by omega),h]
    simp [ite_and]

def pos (x : Input n) (i : Fin n) (j : Fin x.m) : Fin (n*x.m) :=
  ⟨i.val*x.m+j.val, by
    have := Nat.mul_le_mul_right x.m i.isLt
    rw [Nat.succ_mul] at this
    omega⟩

abbrev Q (n : ℕ) := Frame (fun x : Input n => n*x.m)
def loc (p : Q n) (i : Fin n) : Fin p.1.m :=
  if h : p.2.val - i.val*p.1.m < p.1.m then ⟨_,h⟩ else ⟨0,p.1.hm⟩
def dump (z : ∀ x : Input n, Fin n → Fin x.m → ℝ) (p : Q n) :=
  ∑ i : Fin n, if pos p.1 i (loc p i) = p.2 then z p.1 i (loc p i) else 0

theorem dump_pos (z : ∀ x : Input n, Fin n → Fin x.m → ℝ)
    (x : Input n) (i : Fin n) (j : Fin x.m) :
    dump z ⟨x,pos x i j⟩ = z x i j := by
  let p : Q n := ⟨x,pos x i j⟩
  have eq : loc p i = j := by
    apply Fin.ext
    simp [loc,p,pos,j.isLt]
  unfold dump
  rw [Finset.sum_eq_single i]
  · change (if pos x i (loc p i) = pos x i j then z x i (loc p i) else 0) = _
    rw [eq,if_pos rfl]
  · intro l _ ne
    rw [if_neg]
    exact fun h => ne (addr (congrArg Fin.val h)).1
  · simp

theorem sumCan {v : I → X → ℝ} (h : ∀ i, Can S T (v i)) :
    Can S T (fun x => ∑ i, v i x) := by
  classical
  suffices ∀ t : Finset I, Can S T (fun x => ∑ i ∈ t, v i x) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Can.const _
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem ifLE {a b c d : X → ℝ} (ha : Can S T a) (hb : Can S T b)
    (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x ≤ b x then c x else d x) := by
  simpa only [sub_nonpos] using (ha.sub hb).branch hc hd

theorem ifEQ {a b c d : X → ℝ} (ha : Can S T a) (hb : Can S T b)
    (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x = b x then c x else d x) := by
  convert ifLE ha hb (ifLE hb ha hc hd) hd using 1
  funext x; split_ifs <;> grind

theorem dumpCan {s : Candidate n → ℕ} {z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ}
    (ev : Eval s z) (w : Input n → Data n) (R : Source (Q n) L)
    (rr : Reads R (fun p => p.1))
    (idx : Can R (fun p => p.1.m^2) (fun p => (p.2.val : ℝ)))
    (hw : ∀ i, Can R (fun p => p.1.m^2) (fun p => w p.1 i)) :
    Can R (fun p => p.1.m^2) (dump (fun x => z (x.cand (w x)))) := by
  have hz := (ev R (fun p => p.1) (fun p => w p.1) rr hw).2
  let U := fun p : Q n => p.1.m ^ 2
  have hm : Can R U (fun p => (p.1.m:ℝ)) := narrow rr.size (fun p => sq _)
  unfold dump
  apply sumCan (I := Fin n)
  intro i
  have hi : Can R U (fun p => (i.val:ℝ) * p.1.m) := (Can.const _).mul hm
  have hd : Can R U (fun p => ((p.2.val - i.val*p.1.m : ℕ) : ℝ)) := by
    have hh := ifLE hi idx (idx.sub hi) (Can.const 0)
    convert hh using 1
    funext p
    split
    · next h =>
      rw [Nat.cast_sub (by exact_mod_cast h), Nat.cast_mul]
    · next h =>
      have he : ¬ i.val*p.1.m ≤ p.2.val := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero]
  have hj : Can R U (fun p => ((loc p i).val:ℝ)) := by
    convert ifLE hm hd (Can.const 0) hd using 1
    funext p
    simp only [loc,Nat.cast_le]
    split_ifs <;> first | rfl | exact Nat.cast_zero | omega
  have a := ifEQ (hi.add hj) idx (hz i (fun p => loc p i) hj) (Can.const 0)
  convert a using 1
  funext p
  simp only [Fin.ext_iff,pos]
  congr 1
  norm_cast

theorem absorb (n : ℕ) (hn : 2 ≤ n) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Input n,
      ((K * (x.cost (n * (n-1)/2) + 1 + n*x.m * (x.m^2 + 1)) : ℕ) : ℝ) ≤
        C * (3 : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℤ) * degeneracy x.v) *
          (x.m : ℝ) ^ (n * (n - 1) / 2 + 2) := by
  let p := n * (n-1) / 2
  have hp : 1 ≤ p := by
    have h : 2 ≤ n * (n-1) := by
      simpa using Nat.mul_le_mul hn (show 1 ≤ n - 1 by omega)
    unfold p
    omega
  let A := (K+1) * (2+2*n)
  refine ⟨(A : ℝ) * 3^p, by unfold A; positivity, fun x => ?_⟩
  have hm := x.hm
  have hc : 1 ≤ x.cap := by unfold Input.cap; exact Nat.one_le_pow _ _ (by decide)
  have hm2 : 1 ≤ x.m^2 := Nat.one_le_pow _ _ hm
  have hmc : x.m ≤ (x.m*x.cap)^p := by
    calc
      x.m ≤ x.m*x.cap := Nat.le_mul_of_pos_right _ hc
      _ = (x.m*x.cap)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) hp
  have hcost : x.m * x.m^2 ≤ x.cost p := Nat.mul_le_mul_right _ hmc
  have h1 : 1 ≤ x.cost p := le_trans (show 1 ≤ x.m * x.m^2 by simpa using Nat.mul_le_mul hm hm2) hcost
  have h2 : n*x.m * (x.m^2+1) ≤ 2*n * x.cost p := by
    calc
      _ ≤ n*x.m * (x.m^2+x.m^2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hm2 _)
      _ = 2*n * (x.m*x.m^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcost
  have h3 : K * (x.cost p + 1 + n*x.m * (x.m^2 + 1)) ≤ A * x.cost p := by
    unfold A
    rw [mul_assoc (K+1)]
    exact Nat.mul_le_mul (Nat.le_succ _) (by nlinarith only [h1,h2])
  refine le_trans (Nat.cast_le.mpr h3) (le_of_eq ?_)
  have hdeg : degeneracy x.v = (x.h : ℤ) - 1 := rfl
  have hexp : (3:ℝ)^p * 3^((p:ℤ)*degeneracy x.v) = (3^x.h : ℝ)^p := by
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0), hdeg,
      show (p:ℤ)+p*((x.h:ℤ)-1) = ((x.h*p : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,pow_mul]
  change ((A * x.cost p : ℕ) : ℝ) =
    (A : ℝ) * 3^p * 3^((p:ℤ)*degeneracy x.v) * (x.m:ℝ)^(p+2)
  rw [mul_assoc (A:ℝ),hexp]
  simp only [Input.cost,Input.cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,
    pow_add]
  ring

def winner (s : Candidate n → ℕ) (x : Input n) : Data n :=
  x.search s Finset.univ.toList (fun _ => 0)

theorem compile {s : Candidate n → ℕ} {z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ}
    (ev : Eval s z) (hn : 2 ≤ n) :
    ∃ R : RAMProgram, ∃ C : ℝ, 0 < C ∧ ∀ x : Input n, ∃ t : ℕ,
      (t : ℝ) ≤ C * (3 : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℤ) * degeneracy x.v) *
          (x.m : ℝ) ^ (n * (n - 1) / 2 + 2) ∧
      RAMHaltedWith R (RAMRun R (instanceMem x.v) t) true ∧
      outputAlloc n x.m (RAMRun R (instanceMem x.v) t).mem = z (x.cand (winner s x)) := by
  let e := Fintype.equivFin (Slot n)
  let seed := fun x : Input n => fun j => winner s x (e.symm j)
  let T := fun x : Input n => x.cost (n*(n-1)/2)
  let U := fun x : Input n => x.m ^ 2
  let N := fun x : Input n => n*x.m
  let R := (src n).enter N (fun x _ => seed x)
  let f := fun x : Input n => z (x.cand (winner s x))
  have hn' : Can (src n) T (fun x => (N x:ℝ)) := by
    have h := (Can.const (n:ℝ)).mul (srcReads n).size
    simp only [N,Nat.cast_mul]
    exact narrow h (fun x => (sq x.m).trans (x.cost_ge _))
  have hs : ∀ j, Can (src n) T (fun x => seed x j) := by
    intro j
    have h := searchCan ev Finset.univ.toList (srcReads n)
      (fun _ _ => 0) (fun _ => Can.const _) (e.symm j)
    simpa only [T,seed,winner,id_eq,Finset.length_toList,Finset.card_univ,pair_card] using h
  have ho : Can R (fun p => U p.1) (dump f) := by
    apply dumpCan ev (winner s) R (srcReads n).enter
    · exact Can.par (S:=R) (Sum.inr none)
    · intro i
      have h := Can.par (S:=R) (T:=fun p => U p.1) (Sum.inr (some (e i)))
      simpa [R,U,Source.enter,seed] using h
  obtain ⟨P,K,hP⟩ := scan_compiles (src n) (fun x => instanceMem x.v) (fun _ _ => rfl)
    T U N seed (dump f) hn' hs ho
  obtain ⟨C,hC,hbound⟩ := absorb n hn K
  refine ⟨P,C,hC,fun x => ?_⟩
  obtain ⟨t,ht,hh,hout⟩ := hP x
  refine ⟨t,(Nat.cast_le.mpr ht).trans (hbound x),hh,?_⟩
  ext i j
  have he := (hout (pos x i j)).trans (dump_pos f x i j)
  simpa only [pos,Nat.cast_add,Nat.cast_mul,outputAlloc,outCell,add_assoc] using he

end SupportSearch
open SupportSearch

theorem solution (n : ℕ) (hn : 2 ≤ n) (F : Fairness) (b : ℕ) :
    ∃ R : RAMProgram, ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ v : Fin n → Fin m → ℝ,
        (∃ y z, IsParetoOptimal v y ∧ numSharings y ≤ b ∧
          IsFeasible z ∧ IsFair F v z ∧ consumptionGraph z ⊆ consumptionGraph y) →
        HaltsWithOutputWithin n m R (instanceMem v)
          (K * (3 : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℤ) * degeneracy v) *
            (m : ℝ) ^ (n * (n - 1) / 2 + 2))
          (fun z => IsFeasible z ∧ IsFair F v z ∧
            ∃ y, IsParetoOptimal v y ∧ numSharings y ≤ b ∧
              consumptionGraph z ⊆ consumptionGraph y ∧
              ∀ y' z', IsParetoOptimal v y' → numSharings y' ≤ b →
                IsFeasible z' → IsFair F v z' → consumptionGraph z' ⊆ consumptionGraph y' →
                numSharings y ≤ numSharings y') := by
  obtain ⟨s,z,sound,complete,can⟩ := scan_candidate n hn F b
  have ev : Eval s z := by
    intro X L S f u r hu
    exact can S (fun x => (f x).cand (u x)) (fun x p => u x (some (true,p)))
      (fun x p => u x (some (false,p))) (fun _ _ _ => Iff.rfl) r.size r.val
      (fun _ => hu _) (fun _ => hu _)
  obtain ⟨R,C,hC,run⟩ := compile ev hn
  refine ⟨R,C,hC,?_⟩
  intro m hm v h
  let x : Input n := ⟨m,hm,v⟩
  let d := x.cand (winner s x)
  have best (y u : Fin n → Fin m → ℝ) (hy : IsParetoOptimal v y)
      (hc : numSharings y ≤ b) (hu : IsFeasible u) (hf : IsFair F v u)
      (hg : consumptionGraph u ⊆ consumptionGraph y) :
      s d ≤ numSharings y := by
    obtain ⟨a,k,hk,ha⟩ := pairCode_cover hm v y hy
    let c : Candidate n := ⟨m,v,allows v a (fun p => (k p : ℝ) / count v p (a p))⟩
    have he := complete c y u hy hc ha hu hf hg
    rw [← he]
    have hl := x.search_le s Finset.univ.toList (fun _ => 0) a
      (fun p => ⟨k p,hk p⟩) (by simp)
    rw [x.search_value] at hl
    exact Nat.cast_le (α:=ℝ) |>.mp hl
  obtain ⟨y,u,hy,hb,hu,hf,hg⟩ := h
  have hsd := (best y u hy hb hu hf hg).trans hb
  obtain ⟨hs,⟨hz,hfair,_⟩,y',hy',he,hsu⟩ := sound d hsd
  have hval := he.trans hs.symm
  obtain ⟨t,ht,halt,ho⟩ := run x
  refine ⟨t,ht,halt,?_⟩
  change outputAlloc n m (RAMRun R (instanceMem v) t).mem = z d at ho
  rw [ho]
  exact ⟨hz,hfair,y',hy',hval.le.trans hsd,hsu,
    fun y'' u' hy'' hc hu' hf' hg' => hval.le.trans (best y'' u' hy'' hc hu' hf' hg')⟩
