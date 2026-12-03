-- Prove2me | solution 1 for EfronBroadcast.Main.split_validity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:07:26.486206+00:00
-- url     : https://prove2.me/submissions/438802c0-9eee-4a50-880d-3baab7b6e6d9

import Mathlib
import Definitions.hex_0c.hex_c5.Def_EfronBroadcast_Main_Bisect
set_option autoImplicit false
namespace EfronBroadcast.Main

def rmStep {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
    (counts : X → ℕ × ℕ) (st : BisectReceiver X × (List Bool → ℕ)) (x : X) :
    BisectReceiver X × (List Bool → ℕ) :=
  let σ := S.node x
  let l := (counts x).1
  let r := (counts x).2
  let goLeft := decide (st.2 σ < l)
  let node' := σ ++ [!goLeft]
  let w' := if goLeft then l else r
  let z' := if goLeft then Function.update st.2 σ (st.2 σ + 1) else st.2
  (⟨F, Function.update st.1.node x node', Function.update st.1.weight x w'⟩, z')

def rmOrder {X : Type} [DecidableEq X] (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) : List X :=
  (P.filter (fun x => x ∉ F)).mergeSort (fun x y =>
    (cnt x).1 > (cnt y).1 ∨ ((cnt x).1 = (cnt y).1 ∧ P.idxOf x ≤ P.idxOf y))

lemma receiverMove_eq {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) :
    receiverMove h A P S messages =
      ((rmOrder P (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0))).foldl
        (rmStep S (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0)))
        (⟨rejectCounts N h P S messages, S.node, S.weight⟩,
          fun σ => ((interval (σ ++ [false])) ∩ A).card)).1 := by
  unfold receiverMove
  rfl

lemma fold_rmStep {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
    (cnt : X → ℕ × ℕ) :
    ∀ (L : List X) (start : BisectReceiver X × (List Bool → ℕ)) (done : List X),
      start.1.F = F →
      (∀ z ∈ done, ∃ b, start.1.node z = S.node z ++ [b] ∧
        (start.1.weight z = (cnt z).1 ∨ start.1.weight z = (cnt z).2)) →
      (L.foldl (rmStep S F cnt) start).1.F = F ∧
      ∀ z ∈ done ++ L, ∃ b, (L.foldl (rmStep S F cnt) start).1.node z = S.node z ++ [b] ∧
        ((L.foldl (rmStep S F cnt) start).1.weight z = (cnt z).1 ∨
          (L.foldl (rmStep S F cnt) start).1.weight z = (cnt z).2)
  | [], start, done, hF, hd => by
    simp only [List.foldl_nil, List.append_nil]; exact ⟨hF, hd⟩
  | x :: L, start, done, hF, hd => by
    have := fold_rmStep S F cnt L (rmStep S F cnt start x) (done ++ [x]) (by simp [rmStep]) (by
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        refine ⟨!decide (start.2 (S.node z) < (cnt z).1), by simp [rmStep], ?_⟩
        simp only [rmStep, Function.update_self]
        split_ifs <;> simp
      · have hz' : z ∈ done := by simpa [hzx] using hz
        obtain ⟨b, h1, h2⟩ := hd z hz'
        refine ⟨b, ?_, ?_⟩
        · simp [rmStep, Function.update_of_ne hzx, h1]
        · simpa [rmStep, Function.update_of_ne hzx] using h2)
    simpa [List.foldl_cons, List.append_assoc] using this

lemma receiverMove_spec {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) :
    (receiverMove h A P S messages).F = rejectCounts N h P S messages ∧
    ∀ x ∈ P, x ∉ (receiverMove h A P S messages).F → ∃ b l r,
      (receiverMove h A P S messages).node x = S.node x ++ [b] ∧
      firstCount (messages x) = some (l, r) ∧ l ≤ N / 2 ^ h ∧ r ≤ N / 2 ^ h ∧
      ((receiverMove h A P S messages).weight x = l ∨
        (receiverMove h A P S messages).weight x = r) := by
  rw [receiverMove_eq]
  obtain ⟨hF, hall⟩ := fold_rmStep S (rejectCounts N h P S messages)
    (fun x => (firstCount (messages x)).getD (0, 0))
    (rmOrder P (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0)))
    (⟨rejectCounts N h P S messages, S.node, S.weight⟩,
      fun σ => ((interval (σ ++ [false])) ∩ A).card) [] rfl (by simp)
  refine ⟨hF, ?_⟩
  intro x hx hxF
  rw [hF] at hxF
  have hmem : x ∈ rmOrder P (rejectCounts N h P S messages)
      (fun x => (firstCount (messages x)).getD (0, 0)) := by
    unfold rmOrder
    rw [List.mem_mergeSort]
    simp [hx, hxF]
  obtain ⟨b, hb1, hb2⟩ := hall x (by simpa using hmem)
  have hrej := hxF
  simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
    not_and] at hrej
  have hc := hrej.2 hx
  rcases hfc : firstCount (messages x) with _ | ⟨l, r⟩
  · simp [hfc] at hc
  · simp only [hfc, not_or, not_lt] at hc
    simp only [hfc, Option.getD_some] at hb2
    exact ⟨b, l, r, hb1, rfl, hc.1, hc.2.1, hb2⟩

lemma bisectState_zero {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) :
    bisectState k q A P W adv 0 = initialReceiver A P := by
  simp [bisectState, bisectHistory]

lemma not_corruptAt_of_correct' {n : ℕ} {a : Corruptions n} {p : Party n} (h : IsCorrect a p)
    (r : ℕ) : ¬ IsCorruptAt a r p := by
  rintro ⟨s, hs, -⟩
  simp [IsCorrect] at h
  simp [h] at hs

lemma bisectState_succ {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∃ msgs, bisectState k q A P W adv (h + 1) =
      receiverMove (h + 1) A P (bisectState k q A P W adv h) msgs := by
  have hb : (((bisectHistory k q A P W adv h).getLast?.map BisectLayer.after).getD
      ⟨initialReceiver A P, fun _ => [], fun _ => []⟩).receiver = bisectState k q A P W adv h := by
    unfold bisectState
    rcases (bisectHistory k q A P W adv h).getLast? with _ | l <;> simp
  have e : bisectState k q A P W adv (h + 1) = (bisectLayer k h q A P W adv
      (bisectHistory k q A P W adv h) (((bisectHistory k q A P W adv h).getLast?.map
        BisectLayer.after).getD ⟨initialReceiver A P, fun _ => [], fun _ => []⟩)).after.receiver := by
    simp [bisectState, bisectHistory]
  rw [e]
  simp only [bisectLayer, if_neg (not_corruptAt_of_correct' hq _), hb]
  exact ⟨_, rfl⟩

lemma survivor_spec {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv h).F →
      ((bisectState k q A P W adv h).node x).length = h := by
  induction h with
  | zero => intro x _ _; simp [bisectState_zero, initialReceiver]
  | succ h ih =>
    intro x hx hxF
    obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
    rw [he] at hxF ⊢
    obtain ⟨hF, hs⟩ := receiverMove_spec (h + 1) A P (bisectState k q A P W adv h) msgs
    obtain ⟨b, l, r, hn, -⟩ := hs x hx hxF
    have : x ∉ (bisectState k q A P W adv h).F := by
      intro hc; apply hxF; rw [hF]; unfold rejectCounts; exact Finset.mem_union_left _ hc
    rw [hn, List.length_append, ih x hx this]; rfl

lemma survivor_weight {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv (h + 1)).F →
      (bisectState k q A P W adv (h + 1)).weight x ≤ n / 2 ^ (h + 1) := by
  intro x hx hxF
  obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
  rw [he] at hxF ⊢
  obtain ⟨-, hs⟩ := receiverMove_spec (h + 1) A P (bisectState k q A P W adv h) msgs
  obtain ⟨b, l, r, -, -, hl, hr, hw⟩ := hs x hx hxF
  rcases hw with hw | hw <;> rw [hw] <;> assumption

/-! Interval tree facts. -/

lemma foldl_sub {α : Type} (g : Finset α → Bool → Finset α) (hg : ∀ I b, g I b ⊆ I) :
    ∀ (σ : List Bool) (I : Finset α), σ.foldl g I ⊆ I
  | [], I => by simp
  | b :: σ, I => by
    simp only [List.foldl_cons]
    exact (foldl_sub g hg σ (g I b)).trans (hg I b)

lemma foldl_disj {α : Type} (g : Finset α → Bool → Finset α) (hg : ∀ I b, g I b ⊆ I)
    (hd : ∀ I, Disjoint (g I false) (g I true)) :
    ∀ (σ τ : List Bool) (I : Finset α), σ.length = τ.length → σ ≠ τ →
      Disjoint (σ.foldl g I) (τ.foldl g I)
  | [], [], _, _, h => absurd rfl h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: σ, b :: τ, I, hl, hne => by
    simp only [List.foldl_cons]
    by_cases hab : a = b
    · subst hab
      exact foldl_disj g hg hd σ τ (g I a) (by simpa using hl) (by simpa using hne)
    · refine Disjoint.mono (foldl_sub g hg σ _) (foldl_sub g hg τ _) ?_
      cases a <;> cases b <;> simp at hab
      · exact hd I
      · exact (hd I).symm

lemma interval_disjoint {n : ℕ} (σ τ : List Bool) (hl : σ.length = τ.length) (hne : σ ≠ τ) :
    Disjoint (interval (n := n) σ) (interval τ) := by
  unfold interval
  apply foldl_disj
  · intro I b
    simp only
    split_ifs
    · exact Finset.sdiff_subset
    · intro x hx
      rw [List.mem_toFinset] at hx
      have := List.mem_of_mem_take hx
      rw [List.mem_mergeSort] at this
      exact Finset.mem_toList.mp this
  · intro I
    simp only [Bool.false_eq_true, if_false, if_true]
    exact Finset.disjoint_sdiff
  · exact hl
  · exact hne

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Fold
variable {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
  (cnt : X → ℕ × ℕ) (z₀ : List Bool → ℕ)

/-- Number of processed senders at `σ` that went left. -/
def leftCount (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) (σ : List Bool) : ℕ :=
  (D.toFinset.filter (fun y => S.node y = σ ∧ st.1.node y = σ ++ [false])).card

def FoldInv (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) : Prop :=
  st.1.F = F ∧
  (∀ y, y ∉ D → st.1.node y = S.node y) ∧
  (∀ y ∈ D, (st.1.node y = S.node y ++ [false] ∧ st.1.weight y = (cnt y).1) ∨
    (st.1.node y = S.node y ++ [true] ∧ st.1.weight y = (cnt y).2)) ∧
  (∀ σ, st.2 σ = z₀ σ + leftCount S st D σ) ∧
  (∀ y ∈ D, st.1.node y = S.node y ++ [false] →
    z₀ (S.node y) + leftCount S st D (S.node y) ≤ (cnt y).1) ∧
  (∀ y ∈ D, st.1.node y = S.node y ++ [true] →
    (cnt y).1 ≤ z₀ (S.node y) + leftCount S st D (S.node y))

lemma leftCount_step (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) (x : X)
    (hx : x ∉ D) (σ : List Bool) :
    leftCount S (rmStep S F cnt st x) (D ++ [x]) σ =
      leftCount S st D σ +
        (if S.node x = σ ∧ st.2 (S.node x) < (cnt x).1 then 1 else 0) := by
  unfold leftCount
  have hset : (D ++ [x]).toFinset = insert x D.toFinset := by
    ext y; simp
  rw [hset, Finset.filter_insert]
  have hcongr : D.toFinset.filter (fun y => S.node y = σ ∧
      (rmStep S F cnt st x).1.node y = σ ++ [false]) =
      D.toFinset.filter (fun y => S.node y = σ ∧ st.1.node y = σ ++ [false]) := by
    apply Finset.filter_congr
    intro y hy
    have hyx : y ≠ x := by rintro rfl; exact hx (List.mem_toFinset.mp hy)
    simp [rmStep, Function.update_of_ne hyx]
  have hxn : x ∉ D.toFinset.filter (fun y => S.node y = σ ∧
      (rmStep S F cnt st x).1.node y = σ ++ [false]) := by
    simp [hx]
  have hxc : (S.node x = σ ∧ (rmStep S F cnt st x).1.node x = σ ++ [false]) ↔
      (S.node x = σ ∧ st.2 (S.node x) < (cnt x).1) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      subst h1
      simp only [rmStep, Function.update_self] at h2
      simpa using h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      subst h1
      simp [rmStep, h2]
  by_cases hc : S.node x = σ ∧ st.2 (S.node x) < (cnt x).1
  · rw [if_pos (hxc.mpr hc), Finset.card_insert_of_notMem hxn, hcongr, if_pos hc]
  · rw [if_neg (fun h => hc (hxc.mp h)), hcongr, if_neg hc]; simp

lemma foldInv_step (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) (x : X)
    (hI : FoldInv S F cnt z₀ st D) (hx : x ∉ D) (hle : ∀ y ∈ D, (cnt x).1 ≤ (cnt y).1) :
    FoldInv S F cnt z₀ (rmStep S F cnt st x) (D ++ [x]) := by
  obtain ⟨hF, hN, hW, hZ, hL, hR⟩ := hI
  have hlc := leftCount_step S F cnt st D x hx
  have hnode : ∀ y, y ≠ x → (rmStep S F cnt st x).1.node y = st.1.node y := by
    intro y hy; simp [rmStep, Function.update_of_ne hy]
  have hwt : ∀ y, y ≠ x → (rmStep S F cnt st x).1.weight y = st.1.weight y := by
    intro y hy; simp [rmStep, Function.update_of_ne hy]
  have hnx : (rmStep S F cnt st x).1.node x =
      S.node x ++ [!decide (st.2 (S.node x) < (cnt x).1)] := by simp [rmStep]
  have hwx : (rmStep S F cnt st x).1.weight x =
      if st.2 (S.node x) < (cnt x).1 then (cnt x).1 else (cnt x).2 := by
    simp [rmStep]
  have hzx : (rmStep S F cnt st x).2 = if st.2 (S.node x) < (cnt x).1 then
      Function.update st.2 (S.node x) (st.2 (S.node x) + 1) else st.2 := by
    simp [rmStep]
  refine ⟨by simp [rmStep], ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyx : y ≠ x := by rintro rfl; simp at hy
    rw [hnode y hyx]; exact hN y (by simp_all)
  · intro y hy
    by_cases hyx : y = x
    · subst hyx
      rw [hnx, hwx]
      by_cases hg : st.2 (S.node y) < (cnt y).1 <;> simp [hg]
    · rw [hnode y hyx, hwt y hyx]
      exact hW y (by simpa [hyx] using hy)
  · intro σ
    rw [hlc, hzx]
    by_cases hg : st.2 (S.node x) < (cnt x).1
    · rw [if_pos hg]
      by_cases hσ : S.node x = σ
      · subst hσ
        rw [Function.update_self, if_pos ⟨rfl, hg⟩, hZ]
        omega
      · rw [Function.update_of_ne (Ne.symm hσ), hZ σ]; simp [hσ]
    · rw [if_neg hg, hZ σ]; simp [hg]
  · intro y hy hyl
    rw [hlc]
    by_cases hyx : y = x
    · subst hyx
      rw [hnx] at hyl
      have hg : st.2 (S.node y) < (cnt y).1 := by
        by_contra hg; simp [hg] at hyl
      rw [if_pos ⟨rfl, hg⟩]
      have := hZ (S.node y); omega
    · have hyD : y ∈ D := by simpa [hyx] using hy
      rw [hnode y hyx] at hyl
      have h1 := hL y hyD hyl
      split_ifs with hc
      · have h2 := hZ (S.node x)
        have h3 := hle y hyD
        rw [hc.1] at h2
        have h4 := hc.2
        rw [hc.1] at h4
        omega
      · omega
  · intro y hy hyr
    rw [hlc]
    by_cases hyx : y = x
    · subst hyx
      rw [hnx] at hyr
      have hg : ¬ st.2 (S.node y) < (cnt y).1 := by
        intro hg; simp [hg] at hyr
      have := hZ (S.node y); simp [hg]; omega
    · have hyD : y ∈ D := by simpa [hyx] using hy
      rw [hnode y hyx] at hyr
      have h1 := hR y hyD hyr
      split_ifs <;> omega

lemma foldInv_foldl : ∀ (L : List X) (st : BisectReceiver X × (List Bool → ℕ)) (D : List X),
    FoldInv S F cnt z₀ st D → (D ++ L).Nodup →
    (∀ y ∈ D, ∀ x ∈ L, (cnt x).1 ≤ (cnt y).1) →
    L.Pairwise (fun a b => (cnt b).1 ≤ (cnt a).1) →
    FoldInv S F cnt z₀ (L.foldl (rmStep S F cnt) st) (D ++ L)
  | [], st, D, hI, _, _, _ => by simpa using hI
  | x :: L, st, D, hI, hnd, hle, hpw => by
    rw [List.pairwise_cons] at hpw
    have hxD : x ∉ D := by
      intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 x h x (by simp) rfl
    have key := foldInv_foldl L (rmStep S F cnt st x) (D ++ [x])
      (foldInv_step S F cnt z₀ st D x hI hxD (fun y hy => hle y hy x (by simp)))
      (by simpa using hnd)
      (by
        intro y hy z hz
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hle y hy z (by simp [hz])
        · exact hpw.1 z hz)
      hpw.2
    simpa [List.foldl_cons] using key

end Fold

lemma interval_snoc {n : ℕ} (σ : List Bool) (b : Bool) :
    interval (n := n) (σ ++ [b]) =
      (if b then interval (n := n) σ \ (((interval (n := n) σ).toList.mergeSort
          (fun x y => x.val ≤ y.val)).take ((interval (n := n) σ).card / 2)).toFinset
        else (((interval (n := n) σ).toList.mergeSort
          (fun x y => x.val ≤ y.val)).take ((interval (n := n) σ).card / 2)).toFinset) := by
  conv_lhs => unfold interval
  rw [List.foldl_append]
  rfl

lemma interval_nil {n : ℕ} : interval (n := n) [] = Finset.univ := by simp [interval]

lemma interval_split_card {n : ℕ} (σ : List Bool) (A : Finset (Fin n)) :
    ((interval (σ ++ [false])) ∩ A).card + ((interval (σ ++ [true])) ∩ A).card =
      ((interval σ) ∩ A).card := by
  rw [interval_snoc σ false, interval_snoc σ true]
  simp only [Bool.false_eq_true, if_false, if_true]
  set I := interval (n := n) σ
  set L := ((I.toList.mergeSort (fun x y => x.val ≤ y.val)).take (I.card / 2)).toFinset
  have hL : L ⊆ I := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have := List.mem_of_mem_take hx
    rw [List.mem_mergeSort] at this
    exact Finset.mem_toList.mp this
  have heq : I ∩ A = (L ∩ A) ∪ ((I \ L) ∩ A) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : v ∈ L
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨⟨h1, h3⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
      · exact ⟨hL h1, h2⟩
      · exact ⟨h1, h2⟩
  rw [heq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1

section Order
variable {X : Type} [DecidableEq X]

lemma rmOrder_mem (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) (x : X) :
    x ∈ rmOrder P F cnt ↔ x ∈ P ∧ x ∉ F := by
  simp [rmOrder]

lemma rmOrder_nodup (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) (hP : P.Nodup) :
    (rmOrder P F cnt).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (hP.filter _)

lemma rmOrder_pairwise (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) :
    (rmOrder P F cnt).Pairwise (fun a b => (cnt b).1 ≤ (cnt a).1) := by
  unfold rmOrder
  refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · intro a b hab
    simp only [decide_eq_true_eq] at hab
    omega

end Order

lemma count_invariant {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (hP : P.Nodup) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv h).F →
      (P.toFinset.filter (fun y => y ∉ (bisectState k q A P W adv h).F ∧
        (bisectState k q A P W adv h).node y = (bisectState k q A P W adv h).node x)).card +
        ((interval ((bisectState k q A P W adv h).node x)) ∩ A).card ≤
        (bisectState k q A P W adv h).weight x := by
  induction h with
  | zero =>
    intro x _ _
    rw [bisectState_zero]
    simp only [initialReceiver, interval_nil, Finset.univ_inter]
    refine le_trans (Nat.add_le_add_right
      ((Finset.card_filter_le _ _).trans (List.toFinset_card_le P)) _) ?_
    omega
  | succ h ih =>
    intro x hx hxF
    obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
    rw [he] at hxF ⊢
    set S := bisectState k q A P W adv h with hS
    set F' := rejectCounts n (h + 1) P S msgs with hF'
    set cnt : Party n → ℕ × ℕ := fun x => (firstCount (msgs x)).getD (0, 0) with hcnt
    set z₀ : List Bool → ℕ := fun σ => ((interval (σ ++ [false])) ∩ A).card with hz₀
    set O := rmOrder P F' cnt with hO
    have hR := receiverMove_eq (h + 1) A P S msgs
    have hI := foldInv_foldl S F' cnt z₀ O (⟨F', S.node, S.weight⟩, z₀) []
      ⟨rfl, fun _ _ => rfl, by simp, by simp [leftCount], by simp, by simp⟩
      (by simpa using rmOrder_nodup P F' cnt hP) (by simp) (rmOrder_pairwise P F' cnt)
    rw [List.nil_append] at hI
    rw [hR] at hxF ⊢
    set fin := List.foldl (rmStep S F' cnt) (⟨F', S.node, S.weight⟩, z₀) O with hfin
    obtain ⟨hFF, -, hW, -, hL, hRt⟩ := hI
    rw [hFF] at hxF ⊢
    have hSF : S.F ⊆ F' := by
      intro y hy; rw [hF']; unfold rejectCounts; exact Finset.mem_union_left _ hy
    have hxS : x ∉ S.F := fun h => hxF (hSF h)
    have hxO : x ∈ O := (rmOrder_mem P F' cnt x).mpr ⟨hx, hxF⟩
    -- the rejection test
    have hrej := hxF
    rw [hF'] at hrej
    simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
      not_and] at hrej
    have hc := hrej.2 hx
    obtain ⟨l, r, hfc, hsum⟩ : ∃ l r, firstCount (msgs x) = some (l, r) ∧ S.weight x ≤ l + r := by
      rcases hfc : firstCount (msgs x) with _ | ⟨l, r⟩
      · simp [hfc] at hc
      · simp only [hfc, not_or, not_lt] at hc
        exact ⟨l, r, rfl, hc.2.2⟩
    have hcx : cnt x = (l, r) := by simp [hcnt, hfc]
    set σ := S.node x with hσ
    -- target sets
    have hT : ∀ b : Bool, P.toFinset.filter (fun y => y ∉ F' ∧ fin.1.node y = σ ++ [b]) =
        O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [b]) := by
      intro b
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hyP, hyF, hyn⟩
        have hyO : y ∈ O := (rmOrder_mem P F' cnt y).mpr ⟨hyP, hyF⟩
        refine ⟨hyO, ?_, hyn⟩
        rcases hW y hyO with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          exact List.append_inj_left' (h1.symm.trans hyn) rfl
      · rintro ⟨hyO, -, hyn⟩
        exact ⟨((rmOrder_mem P F' cnt y).mp hyO).1, ((rmOrder_mem P F' cnt y).mp hyO).2, hyn⟩
    have hsplit := interval_split_card σ A
    rcases hW x hxO with ⟨hn, hw⟩ | ⟨hn, hw⟩
    · rw [hn, hw, hT false]
      have := hL x hxO hn
      simp only [leftCount, hcx, hz₀, ← hσ] at this ⊢
      omega
    · rw [hn, hw, hT true]
      have h1 := hRt x hxO hn
      rw [hcx] at h1 hw ⊢
      simp only at h1 ⊢
      set G := O.toFinset.filter (fun y => S.node y = σ) with hG
      have hpart := Finset.card_filter_add_card_filter_not
        (s := G) (fun y => fin.1.node y = σ ++ [false])
      have e1 : G.filter (fun y => fin.1.node y = σ ++ [false]) =
          O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [false]) := by
        rw [hG, Finset.filter_filter]
      have e2 : G.filter (fun y => ¬ fin.1.node y = σ ++ [false]) =
          O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [true]) := by
        rw [hG, Finset.filter_filter]
        apply Finset.filter_congr
        intro y hy
        have hyO := List.mem_toFinset.mp hy
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases hW y hyO with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact absurd (h3.trans (by rw [h1])) h2
          · rw [h3, h1]
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [h2]; simp
      rw [e1, e2] at hpart
      have hGsub : G.card ≤ (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card := by
        apply Finset.card_le_card
        intro y hy
        rw [hG, Finset.mem_filter, List.mem_toFinset] at hy
        have := (rmOrder_mem P F' cnt y).mp hy.1
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨this.1, fun h => this.2 (hSF h), hy.2⟩
      have hih := ih x hx hxS
      simp only [leftCount, hz₀] at h1
      simp only [← hσ] at h1 hpart hih hGsub hsplit ⊢
      omega

end EfronBroadcast.Main


namespace EfronBroadcast.Main

lemma interval_card (k : ℕ) : ∀ τ : List Bool, τ.length ≤ k →
    (interval (n := 2 ^ k) τ).card = 2 ^ (k - τ.length) := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil => intro _; simp [interval_nil]
  | append_singleton τ b ih =>
    intro hl
    simp only [List.length_append, List.length_singleton] at hl ⊢
    have hI := ih (by omega)
    rw [interval_snoc]
    set I := interval (n := 2 ^ k) τ
    set lo := (I.toList.mergeSort (fun x y => x.val ≤ y.val)).take (I.card / 2)
    have hnd : lo.Nodup :=
      ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList I)).sublist
        (List.take_sublist _ _)
    have hlo : lo.toFinset.card = I.card / 2 := by
      rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_mergeSort,
        Finset.length_toList]
      omega
    have hsub : lo.toFinset ⊆ I := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have := List.mem_of_mem_take hx
      rw [List.mem_mergeSort] at this
      exact Finset.mem_toList.mp this
    obtain ⟨m, hm⟩ : ∃ m, k - τ.length = m + 1 := ⟨k - τ.length - 1, by omega⟩
    have hk : k - (τ.length + 1) = m := by omega
    rw [hk]
    rw [hm, pow_succ] at hI
    cases b
    · simp only [Bool.false_eq_true, if_false]; rw [hlo, hI]; simp
    · simp only [if_true]; rw [Finset.card_sdiff_of_subset hsub, hlo, hI]; omega

noncomputable def snap {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) (h : ℕ) :
    BisectSnapshot n :=
  ((bisectHistory k q A P W adv h).getLast?.map BisectLayer.after).getD
    ⟨initialReceiver A P, fun _ => [], fun _ => []⟩

section Snap
variable {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)

lemma snap_receiver (h : ℕ) : (snap k q A P W adv h).receiver = bisectState k q A P W adv h := by
  unfold snap bisectState
  rcases (bisectHistory k q A P W adv h).getLast? with _ | l <;> simp

lemma snap_zero : snap k q A P W adv 0 = ⟨initialReceiver A P, fun _ => [], fun _ => []⟩ := by
  simp [snap, bisectHistory]

lemma snap_succ (h : ℕ) : snap k q A P W adv (h + 1) =
    (bisectLayer k h q A P W adv (bisectHistory k q A P W adv h) (snap k q A P W adv h)).after := by
  simp [snap, bisectHistory]

end Snap

lemma receiverMove_dir {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (hP : P.Nodup) (S : BisectReceiver X) (messages : X → List BisectMessage)
    (x : X) (hx : x ∈ P) (hxF : x ∉ (receiverMove h A P S messages).F) :
    ((receiverMove h A P S messages).node x = S.node x ++ [false] ∧
      (receiverMove h A P S messages).weight x = ((firstCount (messages x)).getD (0, 0)).1) ∨
    ((receiverMove h A P S messages).node x = S.node x ++ [true] ∧
      (receiverMove h A P S messages).weight x = ((firstCount (messages x)).getD (0, 0)).2) := by
  rw [receiverMove_eq] at hxF ⊢
  set F' := rejectCounts N h P S messages
  set cnt : X → ℕ × ℕ := fun x => (firstCount (messages x)).getD (0, 0)
  set z₀ : List Bool → ℕ := fun σ => ((interval (σ ++ [false])) ∩ A).card
  have hI := foldInv_foldl S F' cnt z₀ (rmOrder P F' cnt) (⟨F', S.node, S.weight⟩, z₀) []
    ⟨rfl, fun _ _ => rfl, by simp, by simp [leftCount], by simp, by simp⟩
    (by simpa using rmOrder_nodup P F' cnt hP) (by simp) (rmOrder_pairwise P F' cnt)
  rw [List.nil_append] at hI
  obtain ⟨hFF, -, hW, -⟩ := hI
  rw [hFF] at hxF
  exact hW x ((rmOrder_mem P F' cnt x).mpr ⟨hx, hxF⟩)

lemma senderNode_child (σ : List Bool) (b : Bool) :
    senderNode σ [BisectMessage.node (σ ++ [b])] = σ ++ [b] := by
  cases b <;> simp [senderNode]

lemma valid_inv (k : ℕ) (q : Party (2 ^ k)) (A : Finset (Fin (2 ^ k)))
    (P : List (Party (2 ^ k))) (W : Party (2 ^ k) → Finset (Fin (2 ^ k)))
    (adv : BisectAdversary (2 ^ k)) (hq : IsCorrect adv.corruptions q) (hP : P.Nodup)
    (p : Party (2 ^ k)) (hpP : p ∈ P) (hp : IsCorrect adv.corruptions p)
    (hW0 : A.card + P.length ≤ (W p).card) :
    ∀ h ≤ k, p ∉ (bisectState k q A P W adv h).F ∧
      (bisectState k q A P W adv h).weight p ≤
        ((interval ((bisectState k q A P W adv h).node p)) ∩ W p).card ∧
      (h < k → senderNode ((snap k q A P W adv h).sender p) ((snap k q A P W adv h).inbox p) =
        (bisectState k q A P W adv h).node p) := by
  intro h
  induction h with
  | zero =>
    intro _
    rw [bisectState_zero, snap_zero]
    refine ⟨by simp [initialReceiver], ?_, ?_⟩
    · simpa [initialReceiver, interval_nil] using hW0
    · intro _; simp [senderNode, initialReceiver]
  | succ h ih =>
    intro hk
    obtain ⟨hF0, hw0, hs0⟩ := ih (by omega)
    have hs := hs0 (by omega)
    set B := snap k q A P W adv h with hB
    set S := bisectState k q A P W adv h with hS
    set L := bisectLayer k h q A P W adv (bisectHistory k q A P W adv h) B with hL
    have hBr : B.receiver = S := snap_receiver k q A P W adv h
    have hS1 : bisectState k q A P W adv (h + 1) = L.after.receiver := by
      rw [← snap_receiver, snap_succ]
    have hrecv : L.after.receiver = receiverMove (h + 1) A P S L.counts := by
      rw [← hBr]; simp [hL, bisectLayer, if_neg (not_corruptAt_of_correct' hq _)]
    have hcount : L.counts p = [honestCount (W p) (S.node p)] := by
      rw [← hs]; simp [hL, bisectLayer, hpP, if_neg (not_corruptAt_of_correct' hp _)]
    have hsend : L.after.sender p = S.node p := by
      rw [← hs]; simp [hL, bisectLayer, if_neg (not_corruptAt_of_correct' hp _)]
    have hinbox : L.after.inbox p = if h + 1 < k ∧ p ∈ P ∧ p ∉ L.after.receiver.F then
        [BisectMessage.node (L.after.receiver.node p)] else [] := by
      simp [hL, bisectLayer, if_neg (not_corruptAt_of_correct' hq _)]
    rw [hS1, hrecv]
    set R := receiverMove (h + 1) A P S L.counts with hR
    set σ := S.node p with hσ
    have hlen : σ.length = h := survivor_spec k q A P W adv hq h p hpP hF0
    set l := ((interval (σ ++ [false])) ∩ W p).card with hl
    set r := ((interval (σ ++ [true])) ∩ W p).card with hr
    have hfc : firstCount (L.counts p) = some (l, r) := by
      rw [hcount]; simp [firstCount, honestCount, hl, hr]
    have hcardc : ∀ b : Bool, ((interval (n := 2 ^ k) (σ ++ [b])) ∩ W p).card ≤ 2 ^ k / 2 ^ (h + 1) := by
      intro b
      refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
      rw [interval_card k (σ ++ [b]) (by simp; omega), Nat.pow_div (by omega) (by norm_num)]
      simp [hlen]
    have hsplit := interval_split_card σ (W p)
    have hpR : p ∉ R.F := by
      rw [(receiverMove_spec (h + 1) A P S L.counts).1]
      simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
        not_and]
      refine ⟨hF0, fun _ => ?_⟩
      rw [hfc]
      simp only [not_or, not_lt]
      exact ⟨hcardc false, hcardc true, by omega⟩
    have hdir := receiverMove_dir (h + 1) A P hP S L.counts p hpP hpR
    rw [hfc] at hdir
    simp only [Option.getD_some] at hdir
    refine ⟨hpR, ?_, ?_⟩
    · rcases hdir with ⟨hn, hw⟩ | ⟨hn, hw⟩ <;> rw [hn, hw]
    · intro hk'
      rw [snap_succ, ← hL, hsend, hinbox, hrecv, if_pos ⟨hk', hpP, hpR⟩]
      rw [← hR] at hdir
      rcases hdir with ⟨hn, -⟩ | ⟨hn, -⟩ <;> rw [hn] <;> exact senderNode_child _ _

end EfronBroadcast.Main

open EfronBroadcast.Main in
/-- Claim 18, p. 12 (PDF p. 13). -/
theorem solution (k t : ℕ) (ht : t < 2 ^ k) (q : Party (2 ^ k))
    (A : Finset (Fin (2 ^ k))) (P : List (Party (2 ^ k)))
    (W : Party (2 ^ k) → Finset (Fin (2 ^ k))) (adv : BisectAdversary (2 ^ k))
    (ha : IsTBounded adv.corruptions t) (hi : SplitInput adv.corruptions A P W)
    (hq : IsCorrect adv.corruptions q) :
    ∀ p ∈ P, IsCorrect adv.corruptions p →
      ∃ v, bisectOutput k q A P W adv p = some v ∧ v ∈ W p ∧ v ∉ A := by
  intro p hpP hp
  have hW0 : A.card + P.length ≤ (W p).card := by
    have := hi.2 p hpP hp; omega
  obtain ⟨hF, hw, -⟩ := valid_inv k q A P W adv hq hi.1 p hpP hp hW0 k le_rfl
  set S := bisectState k q A P W adv k with hS
  have hlen : (S.node p).length = k := survivor_spec k q A P W adv hq k p hpP hF
  have hI1 : (interval (n := 2 ^ k) (S.node p)).card = 1 := by
    rw [interval_card k _ hlen.le, hlen]; simp
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hI1
  have hcnt := count_invariant k q A P W adv hq hi.1 k p hpP hF
  rw [← hS] at hcnt
  have hpos : 1 ≤ (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node p)).card :=
    Finset.card_pos.mpr ⟨p, by simp [hpP, hF]⟩
  rw [hv] at hcnt hw
  have hWle : ({v} ∩ W p).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  have hA0 : ({v} ∩ A).card = 0 := by omega
  have hW1 : 0 < ({v} ∩ W p).card := by omega
  refine ⟨v, ?_, ?_, ?_⟩
  · simp only [bisectOutput, leafOutput]
    rw [if_pos ⟨hpP, hF⟩, hv, Finset.toList_singleton]
    rfl
  · obtain ⟨w, hw'⟩ := Finset.card_pos.mp hW1
    rw [Finset.mem_inter, Finset.mem_singleton] at hw'
    exact hw'.1 ▸ hw'.2
  · intro hvA
    have : v ∈ ({v} ∩ A) := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvA⟩
    rw [Finset.card_eq_zero] at hA0
    rw [hA0] at this
    simp at this
