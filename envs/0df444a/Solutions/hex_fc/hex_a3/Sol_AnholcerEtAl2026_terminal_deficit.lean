-- Prove2me | solution 1 for AnholcerEtAl2026.terminal_deficit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:50:13.810732+00:00
-- url     : https://prove2.me/submissions/6c151ba9-752d-4ea5-8c1d-d559e0aac20e

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Theorems.hex_d3.hex_35.Thm_AnholcerEtAl2026_pair_budget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Find

namespace AnholcerEtAl2026
open Finset

-- The cut and chronological-cost lemmas from DichotomyBound.lean.
private theorem bound_lastTurns_one {n : ℕ} (w : List (Fin n)) (j : Fin n)
    (h : (turnsOf w j).Nonempty) : lastTurns w 1 j = {(turnsOf w j).max' h} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton, Nat.lt_one_iff, card_eq_zero]
  constructor
  · rintro ⟨ht, hlast⟩
    apply le_antisymm (le_max' _ _ ht)
    by_contra! ht'
    have hm : (turnsOf w j).max' h ∈ (turnsOf w j).filter (t < ·) :=
      mem_filter.mpr ⟨max'_mem _ _, ht'⟩
    rw [hlast] at hm
    exact notMem_empty _ hm
  · rintro rfl
    refine ⟨max'_mem _ _, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_filter.mp hx).2.not_ge (le_max' _ _ (mem_filter.mp hx).1)

private theorem bound_lift_nonneg {n : ℕ} (w : List (Fin n))
    (i j : Fin n) (t : Fin w.length) : 0 ≤ liftGain w 1 i j t := by
  rw [liftGain, sub_nonneg]
  exact le_sup' (f := walk w 1 i j) (mem_Icc.mpr ⟨le_rfl, t.isLt⟩)

private def bound_prefixCard {m : ℕ} (S : Finset (Fin m)) (y : ℕ) : ℕ :=
  (S.filter fun t => t.val < y).card

private def bound_suffixCard {m : ℕ} (S : Finset (Fin m)) (s : ℕ) : ℕ :=
  (S.filter fun t => s ≤ t.val).card

private theorem bound_cut_partition {m : ℕ} (S : Finset (Fin m)) (s : ℕ) :
    bound_prefixCard S s + bound_suffixCard S s = S.card := by
  simpa only [bound_prefixCard, bound_suffixCard, not_lt] using
    card_filter_add_card_filter_not (s := S) (fun t : Fin m => t.val < s)

private theorem bound_walk {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) (y : ℕ) :
    walk w 1 i j y = (bound_prefixCard (turnsOf w j \ lastTurns w 1 j) y : ℤ) -
      bound_prefixCard (turnsOf w i) y := by
  let A := univ.filter (fun t : Fin w.length => t.val < y)
  let R := turnsOf w j \ lastTurns w 1 j
  let P := turnsOf w i
  have hR : A.filter (· ∈ R) = R.filter (fun t : Fin w.length => t.val < y) := by
    ext t
    simp [A, and_comm]
  have hP : A.filter (· ∈ P) = P.filter (fun t : Fin w.length => t.val < y) := by
    ext t
    simp [A, and_comm]
  change ∑ t ∈ A, eps w 1 i j t = (bound_prefixCard R y : ℤ) - bound_prefixCard P y
  calc
    _ = ∑ t ∈ A, ((if t ∈ R then (1 : ℤ) else 0) - (if t ∈ P then 1 else 0)) := by
      apply sum_congr rfl
      intro t _
      by_cases hi : w.get t = i
      · simp only [eps, R, P, mem_sdiff, turnsOf, mem_filter, mem_univ, true_and, hi, hij,
          if_true, if_false, false_and, zero_sub]
      · simp only [eps, R, P, mem_sdiff, turnsOf, mem_filter, mem_univ, true_and, hi,
          if_false, sub_zero]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, ← sum_filter, hR, hP]
      simp [bound_prefixCard]

private theorem bound_prefix_trim {n : ℕ} (w : List (Fin n)) (a : Fin n) (y : ℕ) :
    bound_prefixCard (turnsOf w a \ lastTurns w 1 a) y ≤ bound_prefixCard (turnsOf w a) y ∧
    bound_prefixCard (turnsOf w a) y ≤ bound_prefixCard (turnsOf w a \ lastTurns w 1 a) y + 1 := by
  let S := (turnsOf w a).filter (fun t => t.val < y)
  let D := lastTurns w 1 a
  have hD : D.card ≤ 1 := by
    by_cases ha : (turnsOf w a).Nonempty
    · simp [D, bound_lastTurns_one w a ha]
    · simp [D, lastTurns, not_nonempty_iff_eq_empty.mp ha]
  have he : (turnsOf w a \ D).filter (fun t => t.val < y) = S \ (S ∩ D) := by
    ext t
    simp only [S, mem_filter, mem_sdiff, mem_inter]
    tauto
  unfold bound_prefixCard
  rw [he]
  change (S \ (S ∩ D)).card ≤ S.card ∧ S.card ≤ (S \ (S ∩ D)).card + 1
  have hsplit := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := S) (s₂ := D))
  have hremoved := (card_le_card (inter_subset_right (s₁ := S) (s₂ := D))).trans hD
  omega

private theorem cut_charge {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (g : Fin w.length) (s : ℕ) (hgs : g.val < s) (hs : s ≤ w.length) :
    (bound_suffixCard (turnsOf w i) s : ℤ) - bound_suffixCard (turnsOf w j) s - 2 ≤
      liftGain w 1 i j g + liftGain w 1 j i g := by
  have hcut : walk w 1 i j s - walk w 1 i j (g.val + 1) ≤ liftGain w 1 i j g := by
    unfold liftGain
    exact sub_le_sub_right (le_sup' (f := walk w 1 i j) (mem_Icc.mpr ⟨hgs, hs⟩)) _
  have hend : walk w 1 j i w.length - walk w 1 j i (g.val + 1) ≤ liftGain w 1 j i g := by
    unfold liftGain
    exact sub_le_sub_right (le_sup' (f := walk w 1 j i) (mem_Icc.mpr ⟨g.isLt, le_rfl⟩)) _
  rw [bound_walk w hij, bound_walk w hij] at hcut
  rw [bound_walk w hij.symm, bound_walk w hij.symm] at hend
  have hi := bound_cut_partition (turnsOf w i) s
  have hj := bound_cut_partition (turnsOf w j) s
  have hfull (a : Fin n) : bound_prefixCard (turnsOf w a) w.length = (turnsOf w a).card := by
    simp [bound_prefixCard]
  have htrim_i_end := (bound_prefix_trim w i w.length).2
  have htrim_j_cut := (bound_prefix_trim w j s).2
  have htrim_i_g := (bound_prefix_trim w i (g.val + 1)).1
  have htrim_j_g := (bound_prefix_trim w j (g.val + 1)).1
  rw [hfull j] at hend
  rw [hfull i] at htrim_i_end
  omega

private def bound_outside {n : ℕ} (w : List (Fin n)) (i j : Fin n) : Finset (Fin w.length) :=
  univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j)

private theorem bound_suffix_univ {m s : ℕ} (hs : s < m) :
    bound_suffixCard (univ : Finset (Fin m)) s = m - s := by
  unfold bound_suffixCard
  rw [show (univ.filter fun t : Fin m => s ≤ t.val) = Ici (⟨s, hs⟩ : Fin m) by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]]
  exact Fin.card_Ici _

private theorem bound_cval_lt_F {n : ℕ} (w : List (Fin n)) (a : Fin n)
    (hd : 1 < (turnsOf w a).card) (t : Fin w.length) (ht : t ∈ turnsOf w a) :
    cval w t < F w a := by
  have hpos : 0 < ((turnsOf w a).erase t).card := by
    rw [card_erase_of_mem ht]
    omega
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  have hle := single_le_sum (f := cval w) (fun _ _ => Nat.zero_le _) hu
  have hu_pos : 0 < cval w u := Nat.sub_pos_of_lt u.isLt
  have hsum := sum_erase_add (turnsOf w a) (cval w) ht
  unfold F
  omega

-- The turn-count and EFX defect lemmas from BalancedBlocks.lean.
private theorem balanced_card_turns {α : Type*} (w : List α) (p : α → Prop)
    [DecidablePred p] :
    (univ.filter fun t : Fin w.length => p (w.get t)).card =
      w.countP (fun x => decide (p x)) := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => p (w.get t))
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  calc
    _ = (List.finRange w.length).countP (fun t => decide (p (w.get t))) := h
    _ = ((List.finRange w.length).map w.get).countP (fun x => decide (p x)) := by
      simp only [List.countP_map, Function.comp_def]
    _ = _ := congrArg (List.countP _) hm

private theorem balanced_defect_nonpos {n : ℕ} (G : SimpleGraph (Fin n))
    (w : List (Fin n)) (hu : Universal G w) {i j : Fin n} (hij : G.Adj i j)
    (hj : (turnsOf w j).Nonempty) : maxDefect w 1 i j ≤ 0 := by
  classical
  rw [maxDefect, sup'_le_iff]
  intro σ _
  let s := bundle σ (turnFn w) j
  have hs : s.Nonempty := hj.image _
  have hspos := hs.card_pos
  rw [efhxDefect, sub_nonpos, sup'_le_iff]
  intro u hu'
  change u ∈ s.powersetCard (s.card - min 1 s.card) at hu'
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hu'
  have hd : (s \ u).card = 1 := by
    rw [card_sdiff_of_subset hsub, hc]
    omega
  obtain ⟨g, hg⟩ := card_eq_one.mp hd
  have hgs : g ∈ s := (mem_sdiff.mp (by rw [hg]; exact mem_singleton_self g)).1
  rw [← Finset.sdiff_sdiff_eq_self hsub, hg]
  exact_mod_cast hu σ i j hij g hgs

private theorem terminal_turns_card {n : ℕ} (w : List (Fin n)) (i : Fin n) :
    (turnsOf w i).card = w.count i := by
  rw [turnsOf, balanced_card_turns w (· = i), List.count_eq_countP]
  apply List.countP_congr
  simp

private theorem terminal_outside_card {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (bound_outside w i j).card = w.length - w.count i - w.count j := by
  have hd : Disjoint (turnsOf w i) (turnsOf w j) := by
    rw [disjoint_left]
    intro t hi hj
    exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have he : bound_outside w i j = univ \ (turnsOf w i ∪ turnsOf w j) := by
    ext t
    simp [bound_outside, turnsOf, not_or]
  rw [he, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hd,
    terminal_turns_card, terminal_turns_card]
  simp [Nat.sub_sub]

private theorem terminal_last_of {n : ℕ} (w : List (Fin n)) {i : Fin n} (hi : (turnsOf w i).Nonempty)
    (p : Fin w.length) (hp : w.get p = i) (hmax : ∀ t : Fin w.length, w.get t = i → t ≤ p) :
    lastTurns w 1 i = {p} := by
  rw [bound_lastTurns_one w i hi]
  congr 1
  have hp' : p ∈ turnsOf w i := mem_filter.mpr ⟨mem_univ _, hp⟩
  exact le_antisymm (hmax _ (mem_filter.mp (max'_mem _ hi)).2) (le_max' _ _ hp')

private theorem terminal_next {n : ℕ} (w : List (Fin n)) (i j : Fin n) (g q : Fin w.length)
    (hgq : g < q) (hq : w.get q = i ∨ w.get q = j) :
    ∃ t : Fin w.length, g < t ∧ t ≤ q ∧ (w.get t = i ∨ w.get t = j) ∧
      ∀ s : Fin w.length, g < s → s < t → w.get s ≠ i ∧ w.get s ≠ j := by
  let Y := univ.filter fun t : Fin w.length => g < t ∧ (w.get t = i ∨ w.get t = j)
  have hqY : q ∈ Y := mem_filter.mpr ⟨mem_univ _, hgq, hq⟩
  let t := Y.min' ⟨q, hqY⟩
  obtain ⟨hgt, ht⟩ := (mem_filter.mp (min'_mem Y ⟨q, hqY⟩)).2
  refine ⟨t, hgt, min'_le Y q hqY, ht, ?_⟩
  intro s hgs hst
  exact not_or.mp fun hs => hst.not_ge (min'_le Y s (mem_filter.mpr ⟨mem_univ _, hgs, hs⟩))

private theorem terminal_card_le_sum {α : Type*} [DecidableEq α] {A E H : Finset α} {gain : α → ℤ}
    (hE : E ⊆ A) (hH : H ⊆ A) (hd : Disjoint E H) (hnonneg : ∀ g ∈ A, 0 ≤ gain g)
    (he : ∀ g ∈ E, 1 ≤ gain g) (hh : ∀ g ∈ H, 1 ≤ gain g) :
    (E.card : ℤ) + H.card ≤ ∑ g ∈ A, gain g := by
  calc
    _ = (∑ _ ∈ E, (1 : ℤ)) + ∑ _ ∈ H, (1 : ℤ) := by simp
    _ ≤ (∑ g ∈ E, gain g) + ∑ g ∈ H, gain g := add_le_add (sum_le_sum he) (sum_le_sum hh)
    _ = ∑ g ∈ E ∪ H, gain g := (sum_union hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset hE hH) (fun g hg _ => hnonneg g hg)

/-- The turns outside the two busiest agents are bounded by `2 * n - 1`. -/
private theorem terminal_deficit_proof
    (universal_iff_exact : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
      Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    (pair_budget : ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n),
      i ≠ j → (turnsOf w i).Nonempty → (turnsOf w j).Nonempty → ∀ h : ℕ,
      maxDefect w h i j ≤ 0 → maxDefect w h j i ≤ 0 →
      (∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
          (liftGain w h i j g + liftGain w h j i g) ≤
        ((∑ t ∈ lastTurns w h i, cval w t + ∑ t ∈ lastTurns w h j, cval w t : ℕ) : ℤ)) ∧
      ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
        (∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j) →
        y ∉ lastTurns w h i → y ∉ lastTurns w h j →
        1 ≤ liftGain w h i j g + liftGain w h j i g)
    {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : Universal ⊤ w)
    (hm : n < w.length) (y z : Fin n) (hyz : y ≠ z) (hy : ∀ x, w.count x ≤ w.count y)
    (hz : ∀ x, x ≠ y → w.count x ≤ w.count z) :
    w.length - w.count y - w.count z ≤ 2 * n - 1 := by
  classical
  suffices ∃ i j : Fin n, i ≠ j ∧ (bound_outside w i j).card ≤ 2 * n - 1 by
    obtain ⟨i, j, hij, hcard⟩ := this
    have hsum : w.count i + w.count j ≤ w.count y + w.count z := by
      by_cases hj : j = y
      · subst j
        have := hz i hij
        omega
      · have := hz j hj
        have := hy i
        omega
    calc
      _ = (bound_outside w y z).card := (terminal_outside_card w hyz).symm
      _ ≤ (bound_outside w i j).card := by
        rw [terminal_outside_card w hyz, terminal_outside_card w hij]
        omega
      _ ≤ _ := hcard
  have hadj {i j : Fin n} (hij : i ≠ j) : (⊤ : SimpleGraph (Fin n)).Adj i j := by
    simpa using hij
  have hfull (i : Fin n) : (turnsOf w i).Nonempty := by
    have hex : ∃ j : Fin n, 1 < (turnsOf w j).card := by
      by_contra! hall
      have hsum : (∑ j : Fin n, (turnsOf w j).card) = w.length := by
        simpa only [turnsOf, mem_univ, filter_true, card_univ, Fintype.card_fin] using
          sum_card_fiberwise_eq_card_filter (univ : Finset (Fin w.length))
            (univ : Finset (Fin n)) w.get
      have hle : (∑ j : Fin n, (turnsOf w j).card) ≤ ∑ _ : Fin n, 1 :=
        sum_le_sum fun j _ => hall j
      simp [hsum] at hle
      omega
    obtain ⟨j, hj⟩ := hex
    have hjne := card_pos.mp (show 0 < (turnsOf w j).card by omega)
    by_contra hi
    have hij : i ≠ j := fun e => hi (e ▸ hjne)
    have hzero : F w i = 0 := by simp [F, not_nonempty_iff_eq_empty.mp hi]
    have harc := (universal_iff_exact ⊤ w).mp hw i j (hadj hij) hjne
    have hlam : 0 ≤ Lam w 1 i j := sum_nonneg (fun t _ => bound_lift_nonneg w i j t)
    have hlt := bound_cval_lt_F w j hj _ (max'_mem _ hjne)
    omega
  let last : Fin w.length := ⟨w.length - 1, by omega⟩
  have hlast (t : Fin w.length) : t ≤ last := by change t.val ≤ w.length - 1; omega
  let u := w.get last
  let Tail (k : ℕ) := ∀ t : Fin w.length, k ≤ t.val → w.get t = u
  have htlast : Tail last.val := fun t ht => congrArg w.get (le_antisymm (hlast t) ht)
  have htail_exists : ∃ k, Tail k := ⟨last.val, htlast⟩
  let s := Nat.find htail_exists
  have htail : Tail s := Nat.find_spec htail_exists
  have hs : s ≤ last.val := Nat.find_min' htail_exists htlast
  have hslen : s < w.length := hs.trans_lt last.isLt
  have hspos : 0 < s := by
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨v, hv⟩ := exists_ne u
    obtain ⟨t, ht⟩ := hfull v
    by_contra! hz
    exact hv ((mem_filter.mp ht).2.symm.trans (htail t (by omega)))
  let q : Fin w.length := ⟨s - 1, by omega⟩
  have hqval : q.val + 1 = s := by change s - 1 + 1 = s; omega
  have hqu : w.get q ≠ u := by
    intro hq
    refine Nat.find_min htail_exists (show q.val < s by omega) ?_
    intro t ht
    by_cases hts : s ≤ t.val
    · exact htail t hts
    · exact (congrArg w.get (Fin.ext (show t.val = q.val by omega))).trans hq
  let start : Fin w.length := ⟨s, hslen⟩
  let r := w.length - s
  have hrpos : 0 < r := Nat.sub_pos_of_lt hslen
  have hlen : w.length = s + r := by dsimp [r]; omega
  have hstart : start.val = s := rfl
  have hlastval : last.val + 1 = w.length := by change w.length - 1 + 1 = w.length; omega
  have hulast : lastTurns w 1 u = {last} := terminal_last_of w (hfull u) last rfl (fun t _ => hlast t)
  have hpair (p : Fin w.length) (hpu : w.get p ≠ u)
      (hpmax : ∀ t : Fin w.length, w.get t = w.get p → t ≤ p) := by
    let v := w.get p
    have huv : u ≠ v := hpu.symm
    have hvlast := terminal_last_of w (hfull v) p rfl hpmax
    obtain ⟨hbudget, hstep⟩ := pair_budget w u v huv (hfull u) (hfull v) 1
      (balanced_defect_nonpos ⊤ w hw (hadj huv) (hfull v))
      (balanced_defect_nonpos ⊤ w hw (hadj hpu) (hfull u))
    rw [hulast, hvlast, sum_singleton, sum_singleton, Nat.cast_add] at hbudget
    exact And.intro hbudget hstep
  by_cases hr : 3 ≤ r
  · -- Charge every outside turn at the cut where the final run starts.
    let v := w.get q
    have huv : u ≠ v := hqu.symm
    let A := bound_outside w u v
    refine ⟨u, v, huv, ?_⟩
    have hqmax (t : Fin w.length) (ht : w.get t = v) : t ≤ q := by
      change t.val ≤ q.val
      by_contra! hlt
      exact hqu (ht.symm.trans (htail t (by omega)))
    obtain ⟨hbudget, _⟩ := hpair q hqu hqmax
    change (∑ g ∈ A, (liftGain w 1 u v g + liftGain w 1 v u g)) ≤ _ at hbudget
    have hcost : cval w last + cval w q = r + 2 := by unfold cval; omega
    rw [← Nat.cast_add, hcost] at hbudget
    have hucard : bound_suffixCard (turnsOf w u) s = r := by
      change bound_suffixCard (turnsOf w u) s = w.length - s
      rw [← bound_suffix_univ hslen]
      unfold bound_suffixCard
      congr 1
      ext t
      simp only [turnsOf, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun ht => ⟨htail t ht, ht⟩⟩
    have hvcard : bound_suffixCard (turnsOf w v) s = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htv, hts⟩ := mem_filter.mp ht
      exact huv ((htail t hts).symm.trans (mem_filter.mp htv).2)
    have hcharge (g : Fin w.length) (hg : g ∈ A) :
        (r : ℤ) - 2 ≤ liftGain w 1 u v g + liftGain w 1 v u g := by
      have hgs : g.val < s := by
        by_contra! h
        exact (mem_filter.mp hg).2.1 (htail g h)
      have h := cut_charge w huv g s hgs hslen.le
      simpa [hucard, hvcard] using h
    have hsum : (A.card : ℤ) * ((r : ℤ) - 2) ≤ (r : ℤ) + 2 := calc
      _ = ∑ _ ∈ A, ((r : ℤ) - 2) := by simp [mul_sub]
      _ ≤ _ := (sum_le_sum hcharge).trans (by simpa using hbudget)
    have hsmall : A.card ≤ 5 := by
      by_contra! hbig
      have hmul := mul_le_mul_of_nonneg_right (show (6 : ℤ) ≤ (A.card : ℤ) by exact_mod_cast hbig)
        (show 0 ≤ (r : ℤ) - 2 by omega)
      omega
    change A.card ≤ _
    omega
  · -- A short final run is preceded by a maximal block of distinct non-u owners.
    let block (k : ℕ) := univ.filter (fun t : Fin w.length => k ≤ t.val ∧ t.val < s)
    have hmem {k : ℕ} {t : Fin w.length} : t ∈ block k ↔ k ≤ t.val ∧ t.val < s := by
      simp [block]
    let Good (k : ℕ) := (∀ t ∈ block k, w.get t ≠ u) ∧ Set.InjOn w.get (block k : Set (Fin w.length))
    have hsingle : block q.val = {q} := by
      ext t
      rw [hmem, mem_singleton, Fin.ext_iff]
      omega
    have hgoodq : Good q.val := by
      simpa [Good, hsingle, Set.InjOn, List.get_eq_getElem] using hqu
    have hgood_exists : ∃ k, Good k := ⟨q.val, hgoodq⟩
    let b := Nat.find hgood_exists
    let D := block b
    obtain ⟨hDu, hDinj⟩ := Nat.find_spec hgood_exists
    have hbq : b ≤ q.val := Nat.find_min' hgood_exists hgoodq
    have hqD : q ∈ D := hmem.mpr ⟨hbq, by omega⟩
    have hDcard : D.card ≤ n - 1 := by
      rw [← card_image_of_injOn hDinj]
      calc
        _ ≤ ((univ : Finset (Fin n)).erase u).card := by
          apply card_le_card
          intro x hx
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
          exact mem_erase.mpr ⟨hDu t ht, mem_univ _⟩
        _ = n - 1 := by simp
    by_cases hb : b = 0
    · refine ⟨u, w.get q, hqu.symm, ?_⟩
      have hsub : bound_outside w u (w.get q) ⊆ D.erase q := by
        intro t ht
        have htu := (mem_filter.mp ht).2
        have hts : t.val < s := lt_of_not_ge (fun hh => htu.1 (htail t hh))
        exact mem_erase.mpr ⟨fun e => htu.2 (congrArg w.get e), hmem.mpr ⟨by omega, hts⟩⟩
      have h := card_le_card hsub
      rw [card_erase_of_mem hqD] at h
      omega
    let T : Fin w.length := ⟨b - 1, by omega⟩
    have hTval : T.val + 1 = b := by change b - 1 + 1 = b; omega
    have hchoose : ∃ p ∈ D, w.get T = u ∨ w.get T = w.get p := by
      by_cases hTu : w.get T = u
      · exact ⟨q, hqD, Or.inl hTu⟩
      · by_contra! hnone
        have hinsert : block T.val = insert T D := by
          ext t
          rw [hmem, mem_insert, hmem, Fin.ext_iff]
          omega
        have hTnot : T ∉ D := fun ht => by have := (hmem.mp ht).1; omega
        refine Nat.find_min hgood_exists (show T.val < b by omega) ?_
        change (∀ t ∈ block T.val, w.get t ≠ u) ∧ Set.InjOn w.get (block T.val : Set _)
        rw [hinsert, coe_insert, Set.injOn_insert hTnot]
        constructor
        · intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact hTu
          · exact hDu t ht
        · exact ⟨hDinj, fun ⟨t, ht, he⟩ => (hnone t ht).2 he.symm⟩
    obtain ⟨p, hpD, hTpair⟩ := hchoose
    let v := w.get p
    have hpu : v ≠ u := hDu p hpD
    refine ⟨u, v, hpu.symm, ?_⟩
    obtain ⟨hpb, hps⟩ := hmem.mp hpD
    have hpmax (t : Fin w.length) (ht : w.get t = v) : t ≤ p := by
      change t.val ≤ p.val
      by_contra! hpt
      by_cases hts : s ≤ t.val
      · exact hpu (ht.symm.trans (htail t hts))
      · have he := hDinj (hmem.mpr ⟨hpb.trans hpt.le, lt_of_not_ge hts⟩) hpD ht
        exact hpt.ne (congrArg Fin.val he).symm
    obtain ⟨hbudget, hstep⟩ := hpair p hpu hpmax
    have hvlast := terminal_last_of w (hfull v) p rfl hpmax
    let A := bound_outside w u v
    let E := A.filter (fun t => t < T)
    let H := Ioo p start
    let a := s - p.val - 1
    let gain (g : Fin w.length) := liftGain w 1 u v g + liftGain w 1 v u g
    have hcost : cval w last + cval w p = a + r + 2 := by
      unfold cval
      dsimp [a]
      omega
    have hbudget' : (∑ g ∈ A, gain g) ≤ (a : ℤ) + r + 2 := by
      change (∑ g ∈ A, gain g) ≤ _ at hbudget
      rw [← Nat.cast_add, hcost] at hbudget
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hbudget
    have hHcard : H.card = a := Fin.card_Ioo _ _
    have hDlen : D.card = s - b := by
      have hbcut : b < w.length := by omega
      have hEq : D = Ico (⟨b, hbcut⟩ : Fin w.length) start := by
        ext t
        rw [hmem, mem_Ico]
        rfl
      rw [hEq, Fin.card_Ico]
    have haLt : a < D.card := by rw [hDlen]; dsimp [a]; omega
    have hAcard : A.card ≤ E.card + (D.card - 1) := by
      have hsub : A ⊆ E ∪ D.erase p := by
        intro t ht
        by_cases htT : t < T
        · exact mem_union_left _ (mem_filter.mpr ⟨ht, htT⟩)
        · have ht' := (mem_filter.mp ht).2
          have htb : b ≤ t.val := by
            change ¬ t.val < T.val at htT
            have hne : t.val ≠ T.val := by
              intro h
              have he : t = T := Fin.ext h
              exact hTpair.elim (fun hu => ht'.1 (he ▸ hu)) (fun hv => ht'.2 (he ▸ hv))
            omega
          have hts : t.val < s := lt_of_not_ge (fun h => ht'.1 (htail t h))
          exact mem_union_right _ (mem_erase.mpr ⟨fun e => ht'.2 (congrArg w.get e),
            hmem.mpr ⟨htb, hts⟩⟩)
      exact (card_le_card hsub).trans (by rw [← card_erase_of_mem hpD]; exact card_union_le _ _)
    have hE : ∀ g ∈ E, 1 ≤ gain g := by
      intro g hg
      obtain ⟨hgA, hgT⟩ := mem_filter.mp hg
      obtain ⟨hgu, hgv⟩ := (mem_filter.mp hgA).2
      obtain ⟨t, hgt, htT, htuv, hmid⟩ := terminal_next w u v g T hgT hTpair
      change t.val ≤ T.val at htT
      have htl : t < last := by change t.val < last.val; omega
      have htp : t < p := by change t.val < p.val; omega
      exact hstep g t hgu hgv hgt htuv hmid
        (by rw [hulast, mem_singleton]; exact htl.ne)
        (by rw [hvlast, mem_singleton]; exact htp.ne)
    have hnonneg (g : Fin w.length) (_ : g ∈ A) : 0 ≤ gain g :=
      add_nonneg (bound_lift_nonneg w u v g) (bound_lift_nonneg w v u g)
    have hEsub : E ⊆ A := filter_subset _ _
    by_cases hr1 : r = 1
    · have hcharge : (E.card : ℤ) ≤ ∑ g ∈ A, gain g := by
        simpa using terminal_card_le_sum hEsub (empty_subset A) (disjoint_empty_right E)
          hnonneg hE (fun g hg => (notMem_empty g hg).elim)
      have hle := hcharge.trans hbudget'
      change A.card ≤ _
      omega
    · -- With two final turns, the first is retained and also charges the interval after p.
      have hr2 : r = 2 := by omega
      have hmid (t : Fin w.length) (hpt : p < t) (hts : t < start) : w.get t ≠ u ∧ w.get t ≠ v := by
        have htD : t ∈ D := hmem.mpr ⟨hpb.trans (le_of_lt hpt), hts⟩
        exact ⟨hDu t htD, fun he => hpt.ne (hDinj htD hpD he).symm⟩
      have hHsub : H ⊆ A := by
        intro g hg
        obtain ⟨hpg, hgs⟩ := mem_Ioo.mp hg
        exact mem_filter.mpr ⟨mem_univ _, hmid g hpg hgs⟩
      have hdisj : Disjoint E H := by
        rw [disjoint_left]
        intro g hge hgh
        have hlt : g.val < T.val := (mem_filter.mp hge).2
        have hgt : p.val < g.val := (mem_Ioo.mp hgh).1
        omega
      have hH : ∀ g ∈ H, 1 ≤ gain g := by
        intro g hg
        obtain ⟨hpg, hgs⟩ := mem_Ioo.mp hg
        obtain ⟨hgu, hgv⟩ := hmid g hpg hgs
        have hsl : start < last := by change s < last.val; omega
        have hsp : p < start := hps
        exact hstep g start hgu hgv hgs (Or.inl (htail start le_rfl))
          (fun t hgt hts => hmid t (hpg.trans hgt) hts)
          (by rw [hulast, mem_singleton]; exact hsl.ne)
          (by rw [hvlast, mem_singleton]; exact hsp.ne.symm)
      have hle := (terminal_card_le_sum hEsub hHsub hdisj hnonneg hE hH).trans hbudget'
      rw [hHcard] at hle
      change A.card ≤ _
      omega

end AnholcerEtAl2026


open AnholcerEtAl2026

theorem solution {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : Universal ⊤ w)
    (hm : n < w.length) (y z : Fin n) (hyz : y ≠ z) (hy : ∀ x, w.count x ≤ w.count y)
    (hz : ∀ x, x ≠ y → w.count x ≤ w.count z) :
    w.length - w.count y - w.count z ≤ 2 * n - 1 :=
  terminal_deficit_proof universal_iff_exact pair_budget hn w hw hm y z hyz hy hz
