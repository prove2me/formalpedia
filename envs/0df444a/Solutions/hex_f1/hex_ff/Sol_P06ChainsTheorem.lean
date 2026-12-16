-- Prove2me | solution 1 for P06ChainsTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:49:08.626905+00:00
-- url     : https://prove2.me/submissions/bb5dcc80-9621-41c9-af93-e6d311741f44

import Definitions.hex_82.hex_31.Def_P06ChainsResult
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum


open Finset
namespace ChainStride
set_option maxHeartbeats 700000

private theorem smallBlock {d : ℕ} (hd : 0<d) (A : Finset ℕ) (ha : d ≤ A.card) (w : ℕ → ℕ) :
    ∃ B ⊆ A, B.Nonempty ∧ B.card ≤ d ∧ d ∣ ∑ i ∈ B, w i := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨D,hD,cd⟩ := exists_subset_card_eq ha
  let pref (i : ℕ) := D.filter (· < i)
  let r (i : ℕ) : ZMod d := ↑(∑ j ∈ pref i, w j)
  let m := D.sup id + 1
  have le (i) (hi : i ∈ D) : i < m := Nat.lt_succ_of_le (le_sup (f:=id) hi)
  have out : m ∉ D := fun h => (lt_irrefl m) (le m h)
  have cc : (univ : Finset (ZMod d)).card < (insert m D).card := by
    rw [card_insert_of_notMem out,cd,card_univ,ZMod.card];omega
  obtain ⟨a,ha,b,hb,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to cc (f:=r) (by simp [Set.MapsTo])
  suffices aux : ∀ i ∈ insert m D, ∀ j ∈ insert m D, i<j → r i = r j →
      ∃ B ⊆ A, B.Nonempty ∧ B.card ≤ d ∧ d ∣ ∑ t ∈ B, w t by
    rcases ne.lt_or_gt with p|p
    · exact aux a ha b hb p he
    · exact aux b hb a ha p he.symm
  intro i hi j hj lt eq
  have ii : i ∈ D := by
    rcases mem_insert.mp hi with rfl|h
    · rcases mem_insert.mp hj with rfl|v
      · omega
      · exact (not_lt_of_ge lt.le (le j v)).elim
    · exact h
  have sub : pref i ⊆ pref j := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 lt⟩
  have s : pref j \ pref i ⊆ D := sdiff_subset.trans (filter_subset _ _)
  refine ⟨_,s.trans hD, ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ii,lt⟩, by simp [pref]⟩⟩,
          (card_le_card s).trans_eq cd, ?_⟩
  have E : (↑(∑ t ∈ pref j \ pref i, w t) : ZMod d) + r i = r j := by
    unfold r;rw [← Nat.cast_add,sum_sdiff sub]
  exact (ZMod.natCast_eq_zero_iff _ _).mp (add_right_cancel (E.trans (eq.symm.trans (zero_add _).symm)))

private theorem thresholds {L q : ℕ} (hl : 2 ≤ L) (hq : 0 < q)
    (H : ∀ d, 0<d → d≤L → d ∣ q) : L*(L-1) ≤ q ∧ (L-2)*L*(L+1) < 4*q := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [add_comm 2] at *
  have pair : (x+1)*(x+2) ∣ q := by
    have c : (x+1).Coprime ((x+1)+1) := Nat.coprime_self_add_right.mpr (by simp)
    exact c.mul_dvd_of_dvd_of_dvd (H _ (by omega) (by omega)) (H _ (by omega) le_rfl)
  have hp := Nat.le_of_dvd hq pair
  rw [show x+2-1=x+1 by omega, Nat.add_sub_cancel]
  constructor
  · simpa [Nat.mul_comm] using hp
  · by_cases hx : x≤1
    · rcases (by omega : x=0 ∨ x=1) with rfl|rfl <;> norm_num at * <;> omega
    obtain ⟨a,ha⟩ := pair
    have div : x ∣ 2*a := by
      have h := H x (by omega) (by omega)
      rw [ha,show (x+1)*(x+2)*a=x*((x+3)*a) + 2*a by ring] at h
      simpa using Nat.dvd_sub h (dvd_mul_right x ((x+3)*a))
    have ha' : 0<a := Nat.pos_of_ne_zero (by intro z; simp [z] at ha;omega)
    have w := Nat.le_of_dvd (by omega : 0<2*a) div
    have t := Nat.mul_le_mul_left ((x+1)*(x+2)) w
    have e : 0 < x*(x+2)*(x-1) := by exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [ha]
    have m : x-1+1=x := by omega
    nlinarith only [t,e,congrArg (fun r : ℕ => x*(x+2)*r) m]

private theorem heavy {L q : ℕ} (hl : 2≤L) (hq : (L-2)*L*(L+1)<4*q)
    (I : Finset ℕ) (w : ℕ → ℕ) (hw : ∀ i ∈ I, 0<w i ∧ w i ≤ L)
    (sum : 2*q ≤ ∑ i ∈ I, w i) :
    ∃ d, 0 < d ∧ d ≤ L ∧ L-1 ≤ (I.filter fun i => w i = d).card := by
  by_contra! h
  have eq := sum_fiberwise_of_maps_to (s:=I) (t:=range (L+1)) (g:=w)
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hw i hi).2)) w
  have b : (∑ i ∈ I, w i) ≤ (L-2)*(∑ d ∈ range (L+1), d) := by
    rw [← eq,mul_sum];apply sum_le_sum
    intro d hd
    rw [sum_const_nat (m:=d) (fun i hi => (mem_filter.mp hi).2)]
    by_cases z : d=0
    · simp [z]
    · have h' := h d (by omega) (Nat.le_of_lt_succ (mem_range.mp hd))
      exact Nat.mul_le_mul_right d (by omega)
  have e := sum_range_id_mul_two (L+1)
  rw [Nat.add_sub_cancel] at e
  nlinarith only [b,sum,hq,congrArg (fun r : ℕ => (L-2)*r) e]

private theorem exactSubset {L q : ℕ} (hl : 1 ≤ L) (hq : 0 < q)
    (H : ∀ d, 0<d → d≤L → d ∣ q) (I : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∀ i ∈ I, 0<w i ∧ w i ≤ L) (hs : 2*q ≤ ∑ i ∈ I, w i) :
    ∃ B ⊆ I, (∑ i ∈ B, w i) = q := by
  by_cases one : L=1
  · have cw : ∀ i ∈ I, w i = 1 := fun i hi => le_antisymm ((hw i hi).2.trans_eq one) (hw i hi).1
    rw [sum_const_nat cw,mul_one] at hs
    obtain ⟨S,hS,cs⟩ := exists_subset_card_eq (by omega : q ≤ I.card)
    exact ⟨S,hS,by rw [sum_const_nat (fun i hi => cw i (hS hi)),cs,mul_one]⟩
  have ll : 2 ≤ L := by omega
  obtain ⟨qb,hh⟩ := thresholds ll hq H
  obtain ⟨d,hd,dl,hD⟩ := heavy ll hh I w hw hs
  have div := H d hd dl
  let D := I.filter fun i => w i = d
  have dI : D ⊆ I := filter_subset _ _
  have wd : ∀ i ∈ D, w i = d := fun _ h => (mem_filter.mp h).2
  let R := I \ D
  let U := R.powerset.filter (fun B => (∑ i ∈ B, w i) ≤ q ∧ d ∣ ∑ i ∈ B, w i)
  obtain ⟨B,hB,hmax⟩ := U.exists_max_image card ⟨∅, by simp [U]⟩
  obtain ⟨sB,le,db⟩ := mem_filter.mp hB
  have br : B ⊆ R := mem_powerset.mp sB
  obtain ⟨k,kg⟩ := Nat.dvd_sub div db
  have gap : (∑ i ∈ B, w i) + d*k = q := by omega
  by_cases fit : k ≤ D.card
  · obtain ⟨A,ad,ak⟩ := exists_subset_card_eq fit
    have dis : Disjoint B A := disjoint_left.mpr fun _ hb ha => (mem_sdiff.mp (br hb)).2 (ad ha)
    refine ⟨B ∪ A,union_subset (br.trans sdiff_subset) (ad.trans dI),?_⟩
    rw [sum_union dis,sum_const_nat (fun i hi => wd i (ad hi)),ak,mul_comm k,gap]
  have cd : L-1 ≤ D.card := hD
  have left : d ≤ (R \ B).card := by
    by_contra! lt
    have small : (∑ i ∈ R \ B, w i) ≤ (R \ B).card * L := by
      simpa using sum_le_sum (s:=R \ B) (f:=w) (g:=fun _ => L)
        (fun i hi => (hw i (mem_sdiff.mp (mem_sdiff.mp hi).1).1).2)
    have h1 := sum_sdiff (f:=w) br
    have h2 := sum_sdiff (f:=w) dI
    rw [sum_const_nat wd] at h2
    have t := Nat.mul_le_mul_right L (by omega : (R \ B).card ≤ L-1)
    rw [mul_comm (L-1)] at t
    have v := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge fit) hd
    rw [mul_comm d D.card] at v
    change (∑ i ∈ R, w i) + _ = _ at h2
    omega
  obtain ⟨A,sA,ne,ca,da⟩ := smallBlock hd _ left w
  have dis : Disjoint B A := disjoint_left.mpr fun _ hb ha => (mem_sdiff.mp (sA ha)).2 hb
  have sub : A ⊆ R := sA.trans sdiff_subset
  have sa : (∑ i ∈ A, w i) ≤ d*k := by
    have s : (∑ i ∈ A, w i) ≤ A.card * L := by
      simpa using sum_le_sum (s:=A) (f:=w) (g:=fun _ => L)
        (fun i hi => (hw i (mem_sdiff.mp (sub hi)).1).2)
    exact s.trans (Nat.mul_le_mul ca (by omega))
  have bb : B ∪ A ∈ U := by
    apply mem_filter.mpr
    rw [sum_union dis]
    exact ⟨mem_powerset.mpr (union_subset br sub),by omega,dvd_add db da⟩
  have bad := hmax _ bb
  rw [card_union_of_disjoint dis] at bad
  have n := card_pos.mpr ne
  omega

private theorem midpoint {L q : ℕ} (hl : 1 ≤ L) (hq : 0 < q)
    (H : ∀ d, 0<d → d≤L → d ∣ q) : Universal L q := by
  refine ⟨hq,?_⟩
  intro I len f hlens x y hx hy gap
  let A := I.filter (fun i => x i < y i)
  let w (i : ℕ) := y i - x i
  have large : 2*q ≤ ∑ i ∈ A, w i := by
    have h : (∑ i ∈ I, y i) ≤ (∑ i ∈ I, x i) + ∑ i ∈ A, w i := by
      unfold A; rw [sum_filter,←sum_add_distrib]
      apply sum_le_sum;intro i _;unfold w;split <;> omega
    omega
  obtain ⟨B,hB,e⟩ := exactSubset hl hq H A w (by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact ⟨Nat.sub_pos_of_lt v, (Nat.sub_le ..).trans ((hy i u).trans (hlens i u))⟩) large
  let z := fun i => if i ∈ B then y i else x i
  let t := fun i => if i ∈ B then x i else y i
  have inside : B ⊆ I := hB.trans (filter_subset ..)
  have ez : (∑ i ∈ I, z i) = (∑ i ∈ I, x i) + q := by
    rw [← sum_sdiff inside (f:=z),← sum_sdiff inside (f:=x),add_assoc,← e,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl;intro i hi;exact if_neg (mem_sdiff.mp hi).2
    · apply sum_congr rfl;intro i hi
      have u := (mem_filter.mp (hB hi)).2
      rw [show z i = y i from if_pos hi];unfold w;omega
  have et : (∑ i ∈ I, t i) = (∑ i ∈ I, x i) + q := by
    have both : (∑ i ∈ I, z i) + (∑ i ∈ I, t i) = (∑ i ∈ I, x i) + ∑ i ∈ I, y i := by
      rw [← sum_add_distrib,← sum_add_distrib];apply sum_congr rfl
      intro i _;unfold z t;split <;> omega
    omega
  have ev : (∑ i ∈ I, f i (z i)) + (∑ i ∈ I, f i (t i)) =
      (∑ i ∈ I, f i (x i)) + ∑ i ∈ I, f i (y i) := by
    rw [← sum_add_distrib,← sum_add_distrib];apply sum_congr rfl
    intro i _;unfold z t;split <;> ring
  rcases le_total (∑ i ∈ I, f i (t i)) (∑ i ∈ I, f i (z i)) with h|h
  · exact ⟨z,fun i hi => by unfold z;split;exact hy i hi;exact hx i hi,ez,by linarith only [h,ev]⟩
  · exact ⟨t,fun i hi => by unfold t;split;exact hx i hi;exact hy i hi,et,by linarith only [h,ev]⟩

private theorem divisibility {L q : ℕ} (hq : Universal L q) (d : ℕ) (hd : 0 < d) (dl : d ≤ L) :
    d ∣ q := by
  by_contra hn
  let a := q/d
  let r := q%d
  have rem : 0<r := Nat.pos_of_ne_zero (fun e => hn (Nat.dvd_of_mod_eq_zero e))
  have rm : r < d := Nat.mod_lt q hd
  have div : q = a*d + r := (Nat.div_add_mod' q d).symm
  let b := 2*a+2
  let I := range (b+1)
  have bp : 0 < b := by unfold b;omega
  let x (i : ℕ) := if i=b then d-1-r else if i=0 then d else 0
  let y (i : ℕ) := if i=b then r-1 else d
  let f (i u : ℕ) : ℝ := if u=d then 1 else 0
  have xs : (∑ i ∈ I, x i) = d + (d-1-r) := by
    rw [sum_range_succ];congr 1
    · have e : ∀ i ∈ range b, x i = if i=0 then d else 0 := by
        intro i hi; exact if_neg (ne_of_lt (mem_range.mp hi))
      rw [sum_congr rfl e];simp [bp]
    · simp [x]
  have ys : (∑ i ∈ I, y i) = b*d + (r-1) := by
    rw [sum_range_succ,sum_const_nat (m:=d) (by intro i hi; exact if_neg (ne_of_lt (mem_range.mp hi))),card_range]
    simp [y]
  have g : (∑ i ∈ I, y i) = (∑ i ∈ I, x i) + 2*q := by
    rw [xs,ys];unfold b;nlinarith [show d-1-r+r+1=d by omega,show r-1+1=r by omega]
  obtain ⟨z,_,zs,h⟩ := hq.2 I (fun _ => d) f (fun _ _ => dl) x y
    (fun i _ => by dsimp [x];split_ifs <;> omega) (fun i _ => by dsimp [y];split <;> omega) g
  have xe : (∑ i ∈ I, f i (x i)) = 1 := by
    have E : ∀ i ∈ I, f i (x i) = if i=0 then 1 else 0 := by
      intro i _;dsimp [x,f];split_ifs <;> first | rfl | omega
    rw [sum_congr rfl E];simp [I]
  have ye : (∑ i ∈ I, f i (y i)) = (b : ℝ) := by
    have E : ∀ i ∈ I, f i (y i) = if i=b then 0 else 1 := by
      intro i _;dsimp [y,f];split_ifs <;> first | rfl | omega
    rw [sum_congr rfl E,sum_range_succ,sum_congr (s₂:=range b) (g:=fun _ => (1:ℝ)) rfl (by
      intro i hi;exact if_neg (ne_of_lt (mem_range.mp hi)))];simp
  let S := I.filter (fun i => z i = d)
  have ze : (∑ i ∈ I, f i (z i)) = (S.card : ℝ) := by
    rw [show (S.card : ℝ) = ∑ _i ∈ S, (1:ℝ) by simp];exact (sum_filter ..).symm
  rw [xe,ye,ze] at h
  have card : a+2 ≤ S.card := by
    have hh : 1+b ≤ 2*S.card := by exact_mod_cast h
    unfold b at hh;omega
  have lb := sum_le_sum_of_subset (f:=z) (filter_subset (fun i => z i=d) I)
  rw [sum_const_nat (m:=d) (fun _ hi => (mem_filter.mp hi).2),zs,xs] at lb
  change S.card*d ≤ _ at lb
  nlinarith [Nat.mul_le_mul_right d card,show d-1-r+r+1=d by omega]
end ChainStride

open ChainStride Finset
theorem solution : ∀ L : ℕ, 1 ≤ L →
    (∀ q, ChainStride.Universal L q ↔ 0 < q ∧ ChainStride.period L ∣ q) ∧
    IsLeast {q | ChainStride.Universal L q} (ChainStride.period L) := by
  intro L hL
  have crit : ∀ q, Universal L q ↔ 0 < q ∧ period L ∣ q := by
    intro q
    constructor
    · intro h
      exact ⟨h.1,lcm_dvd fun i hi => divisibility h (i+1) (by omega) (mem_range.mp hi)⟩
    · rintro ⟨hp,h⟩
      apply midpoint hL hp
      rintro (_|d) hd hl
      · omega
      · exact dvd_trans (dvd_lcm (f:=Nat.succ) (mem_range.mpr (by omega : d<L))) h
  have hp : 0 < period L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (by simp))
  exact ⟨crit,(crit _).mpr ⟨hp,dvd_refl _⟩, fun q h => Nat.le_of_dvd ((crit q).mp h).1 ((crit q).mp h).2⟩
