-- Prove2me | solution 1 for EfronBroadcast.Main.retrieval_no_false_blame
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:55:53.460507+00:00
-- url     : https://prove2.me/submissions/9971ad24-c056-4622-bac8-a1a12a9f46d2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0c.hex_c5.Def_EfronBroadcast_Main_Bisect
import Definitions.hex_5f.hex_64.Def_EfronBroadcast_Main_Ladder
import Theorems.hex_2c.hex_fb.Thm_EfronBroadcast_Main_scale_progress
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


namespace EfronBroadcast.Main

/-- Bisect's receiver run for `h` layers on arbitrary delivered counts. -/
noncomputable def iterB {X : Type} [DecidableEq X] {N : ℕ} (A : Finset (Fin N)) (V : List X)
    (msgs : ℕ → X → List BisectMessage) : ℕ → BisectReceiver X
  | 0 => initialReceiver A V
  | h + 1 => receiverMove (h + 1) A V (iterB A V msgs h) (msgs h)

section IterB
variable {X : Type} [DecidableEq X] {N : ℕ} (A : Finset (Fin N)) (V : List X)
  (msgs : ℕ → X → List BisectMessage)

lemma iterB_zero : iterB A V msgs 0 = initialReceiver A V := rfl
lemma iterB_succ (h : ℕ) : iterB A V msgs (h + 1) =
    receiverMove (h + 1) A V (iterB A V msgs h) (msgs h) := rfl

lemma iterB_agree (msgs' : ℕ → X → List BisectMessage) :
    ∀ h, (∀ i < h, msgs i = msgs' i) → iterB A V msgs h = iterB A V msgs' h
  | 0, _ => rfl
  | h + 1, hag => by
    rw [iterB_succ, iterB_succ, iterB_agree msgs' h (fun i hi => hag i (by omega)),
      hag h (by omega)]

lemma iterB_len : ∀ h, ∀ x ∈ V, x ∉ (iterB A V msgs h).F → ((iterB A V msgs h).node x).length = h
  | 0 => by intro x _ _; simp [iterB_zero, initialReceiver]
  | h + 1 => by
    intro x hx hxF
    rw [iterB_succ] at hxF ⊢
    obtain ⟨hF, hs⟩ := receiverMove_spec (h + 1) A V (iterB A V msgs h) (msgs h)
    obtain ⟨b, l, r, hn, -⟩ := hs x hx hxF
    have : x ∉ (iterB A V msgs h).F := by
      intro hc; apply hxF; rw [hF]; unfold rejectCounts; exact Finset.mem_union_left _ hc
    rw [hn, List.length_append, iterB_len h x hx this]; rfl

lemma iterB_weight (h : ℕ) : ∀ x ∈ V, x ∉ (iterB A V msgs (h + 1)).F →
    (iterB A V msgs (h + 1)).weight x ≤ N / 2 ^ (h + 1) := by
  intro x hx hxF
  rw [iterB_succ] at hxF ⊢
  obtain ⟨-, hs⟩ := receiverMove_spec (h + 1) A V (iterB A V msgs h) (msgs h)
  obtain ⟨b, l, r, -, -, hl, hr, hw⟩ := hs x hx hxF
  rcases hw with hw | hw <;> rw [hw] <;> assumption

end IterB

lemma iterB_count {X : Type} [DecidableEq X] {n : ℕ} (A : Finset (Fin n)) (P : List X)
    (MM : ℕ → X → List BisectMessage) (hP : P.Nodup) (h : ℕ) :
    ∀ x ∈ P, x ∉ (iterB A P MM h).F →
      (P.toFinset.filter (fun y => y ∉ (iterB A P MM h).F ∧
        (iterB A P MM h).node y = (iterB A P MM h).node x)).card +
        ((interval ((iterB A P MM h).node x)) ∩ A).card ≤
        (iterB A P MM h).weight x := by
  induction h with
  | zero =>
    intro x _ _
    rw [iterB_zero]
    simp only [initialReceiver, interval_nil, Finset.univ_inter]
    refine le_trans (Nat.add_le_add_right
      ((Finset.card_filter_le _ _).trans (List.toFinset_card_le P)) _) ?_
    omega
  | succ h ih =>
    intro x hx hxF
    rw [iterB_succ] at hxF ⊢
    set msgs := MM h with hmsgs
    set S := iterB A P MM h with hS
    set F' := rejectCounts n (h + 1) P S msgs with hF'
    set cnt : X → ℕ × ℕ := fun x => (firstCount (msgs x)).getD (0, 0) with hcnt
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

/-- Claim 17 for Bisect run on arbitrary counts, `k ≥ 1`. -/
lemma iterB_leaf {X : Type} [DecidableEq X] (k : ℕ) (hk : 1 ≤ k) (A : Finset (Fin (2 ^ k)))
    (V : List X) (msgs : ℕ → X → List BisectMessage) (hV : V.Nodup) (x y : X) (v : Fin (2 ^ k))
    (hx : leafOutput V (iterB A V msgs k) x = some v)
    (hy : leafOutput V (iterB A V msgs k) y = some v) : x = y ∧ v ∉ A := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set S := iterB A V msgs (m + 1) with hS
  have hj : ∀ p, leafOutput V S p = some v → p ∈ V ∧ p ∉ S.F ∧ v ∈ interval (S.node p) := by
    intro p hv
    simp only [leafOutput] at hv
    split_ifs at hv with hc
    exact ⟨hc.1, hc.2, Finset.mem_toList.mp (List.mem_of_mem_head? hv)⟩
  have hkey : ∀ x ∈ V, x ∉ S.F → ((interval (S.node x)) ∩ A).card = 0 ∧
      (V.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card ≤ 1 := by
    intro x hx hxF
    have h1 := iterB_count A V msgs hV (m + 1) x hx hxF
    have h2 := iterB_weight A V msgs m x hx hxF
    rw [Nat.div_self (by positivity)] at h2
    rw [← hS] at h1 h2
    have h3 : 1 ≤ (V.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hx, hxF]⟩
    omega
  obtain ⟨hxV, hxF, hvx⟩ := hj x hx
  obtain ⟨hyV, hyF, hvy⟩ := hj y hy
  refine ⟨?_, ?_⟩
  · by_contra hne
    by_cases hn : S.node x = S.node y
    · have h1 := (hkey x hxV hxF).2
      have h2 : 1 < (V.toFinset.filter (fun z => z ∉ S.F ∧ S.node z = S.node x)).card :=
        Finset.one_lt_card.mpr ⟨x, by simp [hxV, hxF], y, by simp [hyV, hyF, hn], hne⟩
      omega
    · have hd := interval_disjoint (n := 2 ^ (m + 1)) (S.node x) (S.node y)
        (by rw [iterB_len A V msgs _ x hxV hxF, iterB_len A V msgs _ y hyV hyF]) hn
      exact Finset.disjoint_left.mp hd hvx hvy
  · intro hvA
    have h0 := (hkey x hxV hxF).1
    rw [Finset.card_eq_zero] at h0
    have : v ∈ (interval (S.node x)) ∩ A := Finset.mem_inter.mpr ⟨hvx, hvA⟩
    rw [h0] at this
    simp at this

/-! `toChunks` concatenates back to the list. -/

lemma toChunks_go_flatten {α : Type} (n : ℕ) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)),
    (List.toChunks.go n xs acc₁ acc₂).flatten = acc₂.toList.flatten ++ acc₁.toList ++ xs
  | [], acc₁, acc₂ => by simp [List.toChunks.go]
  | x :: xs, acc₁, acc₂ => by
    unfold List.toChunks.go
    split_ifs
    · rw [toChunks_go_flatten n xs]; simp
    · rw [toChunks_go_flatten n xs]; simp

lemma flatten_toChunks {α : Type} (n : ℕ) (l : List α) : (l.toChunks n).flatten = l := by
  rcases l with _ | ⟨x, xs⟩
  · simp [List.toChunks]
  · rcases n with _ | n
    · simp [List.toChunks]
    · simp only [List.toChunks]
      rw [toChunks_go_flatten]; simp

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Mono
variable {n k : ℕ}

/-- Monotonicity facts for the receiver: the initial values stay, and blamed or current senders
are original senders. -/
def RecvMono (A₀ : Finset (Fin (2 ^ k))) (P₀ : List (Party n)) (S : LadderReceiver n k) : Prop :=
  A₀ ⊆ S.A ∧ (∀ p ∈ S.F, p ∈ P₀) ∧ (∀ p ∈ S.P, p ∈ P₀)

variable (A₀ : Finset (Fin (2 ^ k))) (P₀ : List (Party n))

lemma recvMono_startAttempt (M s : ℕ) (S : LadderReceiver n k) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (startAttempt M s S) := by
  unfold startAttempt; split_ifs <;> exact h

lemma recvMono_moveGroups (h' : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : RecvMono A₀ P₀ S) : RecvMono A₀ P₀ (moveGroups h' S inbox) := by
  unfold moveGroups; exact h

lemma recvMono_finishBisect (S : LadderReceiver n k) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (finishBisect S) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold finishBisect
  refine ⟨h1, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact h2 p hp
    · exact h3 p hp.1
  · intro p hp
    exact h3 p (List.mem_of_mem_filter hp)

lemma recvMono_collectData (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : RecvMono A₀ P₀ S) : RecvMono A₀ P₀ (collectData S inbox) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold collectData
  refine ⟨h1.trans Finset.subset_union_left, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact h2 p hp
    · exact h3 p hp.1
  · intro p hp
    exact h3 p (List.mem_of_mem_filter hp)

lemma recvMono_recv (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (ladderReceiverRecv cfg r S inbox) := by
  unfold ladderReceiverRecv
  simp only
  split_ifs
  · exact h
  all_goals first
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_finishBisect A₀ P₀ _ (recvMono_moveGroups A₀ P₀ _ _ _ h)))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_finishBisect A₀ P₀ _ h))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_moveGroups A₀ P₀ _ _ _ h))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _ h)
    | exact recvMono_finishBisect A₀ P₀ _ (recvMono_moveGroups A₀ P₀ _ _ _ h)
    | exact recvMono_finishBisect A₀ P₀ _ h
    | exact recvMono_moveGroups A₀ P₀ _ _ _ h
    | exact h

end Mono

lemma ladderRecvState_zero {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) :
    ladderRecvState I adv 0 = startAttempt I.M 0 ⟨I.A, I.P, ∅, false, 0, [], [], fun _ => ∅⟩ := by
  simp [ladderRecvState, globalState, ladderMachine, ladderLocalInit]

lemma ladderRecvState_succ {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) : ∃ inbox, ladderRecvState I adv (r + 1) =
      ladderReceiverRecv I.toLadderConfig r (ladderRecvState I adv r) inbox := by
  exact ⟨_, rfl⟩

lemma ladder_recvMono {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) : RecvMono I.A I.P (ladderRecvState I adv r) := by
  induction r with
  | zero =>
    rw [ladderRecvState_zero]
    apply recvMono_startAttempt
    exact ⟨subset_rfl, by simp, fun p hp => hp⟩
  | succ r ih =>
    obtain ⟨inbox, he⟩ := ladderRecvState_succ I adv r
    rw [he]
    exact recvMono_recv I.A I.P _ _ _ _ ih

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Attempt
variable {n k : ℕ}

/-- The receiver state with its Bisect receivers replaced. -/
def withBisect (S : LadderReceiver n k) (b : List (BisectReceiver (Party n × ℕ))) :
    LadderReceiver n k := { S with bisect := b }

@[simp] lemma withBisect_A (S : LadderReceiver n k) (b) : (withBisect S b).A = S.A := rfl
@[simp] lemma withBisect_P (S : LadderReceiver n k) (b) : (withBisect S b).P = S.P := rfl
@[simp] lemma withBisect_F (S : LadderReceiver n k) (b) : (withBisect S b).F = S.F := rfl
@[simp] lemma withBisect_done (S : LadderReceiver n k) (b) : (withBisect S b).done = S.done := rfl
@[simp] lemma withBisect_d (S : LadderReceiver n k) (b) : (withBisect S b).d = S.d := rfl
@[simp] lemma withBisect_groups (S : LadderReceiver n k) (b) :
    (withBisect S b).groups = S.groups := rfl
@[simp] lemma withBisect_bisect (S : LadderReceiver n k) (b) : (withBisect S b).bisect = b := rfl
@[simp] lemma withBisect_query (S : LadderReceiver n k) (b) :
    (withBisect S b).query = S.query := rfl
@[simp] lemma withBisect_withBisect (S : LadderReceiver n k) (b b') :
    withBisect (withBisect S b) b' = withBisect S b' := rfl

lemma recv_unfold (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (hE : ¬ ladderE k ≤ r) (hd : S.done = false) :
    ladderReceiverRecv cfg r S inbox =
      (if roundOffset k r = 2 * k + 3 then startAttempt cfg.M (roundScale k (r + 1))
        (collectData (if roundOffset k r = 2 * k + 1 then finishBisect
          (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧ (roundOffset k r - 1) / 2 ≤ k
            then moveGroups ((roundOffset k r - 1) / 2) S inbox else S)
          else (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧
            (roundOffset k r - 1) / 2 ≤ k then moveGroups ((roundOffset k r - 1) / 2) S inbox else S))
          inbox)
      else (if roundOffset k r = 2 * k + 1 then finishBisect
          (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧ (roundOffset k r - 1) / 2 ≤ k
            then moveGroups ((roundOffset k r - 1) / 2) S inbox else S)
          else (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧
            (roundOffset k r - 1) / 2 ≤ k then moveGroups ((roundOffset k r - 1) / 2) S inbox else S))) := by
  unfold ladderReceiverRecv
  rw [if_neg (by rw [hd]; simp [hE])]

lemma recv_done (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (hd : S.done = true) :
    ladderReceiverRecv cfg r S inbox = S := by
  unfold ladderReceiverRecv
  rw [if_pos (Or.inr hd)]

lemma roundOffset_attempt (a i : ℕ) (hi : i < attemptLength k) :
    roundOffset k (a * attemptLength k + i) = i + 1 := by
  have : (a * attemptLength k + i) % attemptLength k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hi
  simp only [roundOffset, this]

lemma zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map (fun g => (g, f g))
  | [] => rfl
  | x :: l => by simp [zip_map_self f l]

lemma moveGroups_map (h : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (f : List (Party n) → BisectReceiver (Party n × ℕ)) (hb : S.bisect = S.groups.map f) :
    ∃ c, moveGroups h S inbox = withBisect S (S.groups.map (fun g =>
      receiverMove h S.A (virtualSenders g S.d) (f g) c)) := by
  refine ⟨?c, ?_⟩
  rotate_left
  unfold moveGroups
  rw [hb, zip_map_self]
  simp only [List.map_map]
  rfl

lemma ladderRecvState_succ' (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∃ inbox, ladderRecvState I adv (r + 1) =
      ladderReceiverRecv I.toLadderConfig r (ladderRecvState I adv r) inbox := ⟨_, rfl⟩

/-- Within an attempt, before line 10: only the Bisect receivers change, by `iterB`. -/
lemma attempt_pre (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ)
    (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d))) :
    ∀ j ≤ 2 * k, ∃ msgs : ℕ → Party n × ℕ → List BisectMessage,
      ladderRecvState I adv (a * attemptLength k + j) =
        withBisect (ladderRecvState I adv (a * attemptLength k))
          ((ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
            iterB (ladderRecvState I adv (a * attemptLength k)).A
              (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d) msgs ((j - 1) / 2))) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ _ => [], ?_⟩
    simp only [Nat.add_zero, Nat.zero_sub, Nat.zero_div, iterB_zero]
    rw [← hb]
    rfl
  | succ j ih =>
    intro hj
    obtain ⟨msgs, he⟩ := ih (by omega)
    obtain ⟨inbox, hs⟩ := ladderRecvState_succ' I adv (a * attemptLength k + j)
    rw [Nat.add_succ, hs, he]
    have hL : attemptLength k = 2 * k + 3 := rfl
    have hE : ¬ ladderE k ≤ a * attemptLength k + j := by
      have : a * attemptLength k + attemptLength k ≤ ladderE k := by
        rw [← Nat.succ_mul]; exact hsched
      omega
    rw [recv_unfold _ _ _ _ hE (by simpa using hd), roundOffset_attempt a j (by rw [hL]; omega)]
    rw [if_neg (by omega), if_neg (by omega)]
    try simp only [Nat.add_sub_cancel]
    by_cases hm : (j + 1) % 2 = 1 ∧ 1 ≤ j / 2 ∧ j / 2 ≤ k
    · rw [if_pos hm]
      obtain ⟨c, hc⟩ := moveGroups_map (j / 2)
        (withBisect S₀ (S₀.groups.map (fun g =>
            iterB S₀.A (virtualSenders g S₀.d) msgs ((j - 1) / 2)))) inbox
        (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs ((j - 1) / 2)) (by simp)
      rw [hc]
      simp only [withBisect_withBisect, withBisect_groups, withBisect_A, withBisect_d]
      refine ⟨Function.update msgs ((j - 1) / 2) c, ?_⟩
      have hj2 : j / 2 = (j - 1) / 2 + 1 := by omega
      try simp only [Nat.add_sub_cancel]
      congr 1
      apply List.map_congr_left
      intro g _
      rw [hj2, iterB_succ, Function.update_self]
      congr 1
      exact iterB_agree _ _ _ _ _ (fun i hi => by rw [Function.update_of_ne (by omega)])
    · rw [if_neg hm]
      refine ⟨msgs, ?_⟩
      try simp only [Nat.add_sub_cancel]
      have : j / 2 = (j - 1) / 2 := by omega
      rw [this]

/-- The end of an attempt: lines 10--14 and the next attempt's start. -/
lemma attempt_end (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ)
    (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d))) :
    ∃ (msgs : ℕ → Party n × ℕ → List BisectMessage) (inbox : List (Party n × LadderMsg n k)),
      ladderRecvState I adv ((a + 1) * attemptLength k) =
        startAttempt I.M (roundScale k ((a + 1) * attemptLength k))
          (collectData (finishBisect (withBisect (ladderRecvState I adv (a * attemptLength k))
            ((ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
              iterB (ladderRecvState I adv (a * attemptLength k)).A
                (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d) msgs k))))
            inbox) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  have hL : attemptLength k = 2 * k + 3 := rfl
  have hE : ∀ j < attemptLength k, ¬ ladderE k ≤ a * attemptLength k + j := by
    intro j hj
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  obtain ⟨msgs, he⟩ := attempt_pre I adv a hsched hd hb (2 * k) le_rfl
  -- round 2k: the last Bisect move, then line 10
  obtain ⟨in1, hs1⟩ := ladderRecvState_succ' I adv (a * attemptLength k + 2 * k)
  rw [he] at hs1
  rw [recv_unfold _ _ _ _ (hE _ (by omega)) (by simpa using hd),
    roundOffset_attempt a _ (by omega), if_neg (by omega), if_pos rfl] at hs1
  obtain ⟨msgs', hU⟩ : ∃ msgs' : ℕ → Party n × ℕ → List BisectMessage,
      (if (2 * k + 1) % 2 = 1 ∧ 1 ≤ (2 * k + 1 - 1) / 2 ∧ (2 * k + 1 - 1) / 2 ≤ k then
        moveGroups ((2 * k + 1 - 1) / 2) (withBisect S₀ (S₀.groups.map (fun g =>
          iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)))) in1
        else withBisect S₀ (S₀.groups.map (fun g =>
          iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)))) =
      withBisect S₀ (S₀.groups.map (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs' k)) := by
    by_cases hk : 1 ≤ k
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
      obtain ⟨c, hc⟩ := moveGroups_map ((2 * k + 1 - 1) / 2)
        (withBisect S₀ (S₀.groups.map (fun g =>
            iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)))) in1
        (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)) (by simp)
      rw [hc]
      simp only [withBisect_withBisect, withBisect_groups, withBisect_A, withBisect_d]
      refine ⟨Function.update msgs ((2 * k - 1) / 2) c, ?_⟩
      have h1 : (2 * k + 1 - 1) / 2 = (2 * k - 1) / 2 + 1 := by omega
      have h2 : k = (2 * k - 1) / 2 + 1 := by omega
      congr 1
      apply List.map_congr_left
      intro g _
      rw [h1, congrArg (iterB S₀.A (virtualSenders g S₀.d)
        (Function.update msgs ((2 * k - 1) / 2) c)) h2]
      rw [iterB_succ, Function.update_self]
      congr 1
      exact iterB_agree _ _ _ _ _ (fun i hi => by rw [Function.update_of_ne (by omega)])
    · rw [if_neg (by omega)]
      refine ⟨msgs, ?_⟩
      have : k = 0 := by omega
      subst this
      rfl
  rw [hU] at hs1
  -- round 2k + 1: nothing happens
  obtain ⟨in2, hs2⟩ := ladderRecvState_succ' I adv (a * attemptLength k + 2 * k + 1)
  rw [show a * attemptLength k + 2 * k + 1 = a * attemptLength k + (2 * k + 1) by ring] at hs2
  rw [show a * attemptLength k + (2 * k + 1) + 1 = a * attemptLength k + (2 * k + 2) by ring] at hs2
  rw [show a * attemptLength k + (2 * k + 1) = a * attemptLength k + 2 * k + 1 by ring] at hs2
  rw [hs1] at hs2
  have hdf : (finishBisect (withBisect S₀ (S₀.groups.map (fun g =>
      iterB S₀.A (virtualSenders g S₀.d) msgs' k)))).done = false := by
    simpa [finishBisect] using hd
  rw [show a * attemptLength k + 2 * k + 1 = a * attemptLength k + (2 * k + 1) by ring] at hs2
  rw [recv_unfold _ _ _ _ (hE _ (by omega)) hdf, roundOffset_attempt a _ (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs2
  -- round 2k + 2: lines 13--14 and the next attempt's start
  obtain ⟨in3, hs3⟩ := ladderRecvState_succ' I adv (a * attemptLength k + (2 * k + 2))
  rw [hs2, recv_unfold _ _ _ _ (hE _ (by omega)) hdf, roundOffset_attempt a _ (by omega),
    if_pos rfl, if_neg (by omega), if_neg (by omega)] at hs3
  refine ⟨msgs', in3, ?_⟩
  have e : (a + 1) * attemptLength k = a * attemptLength k + (2 * k + 2) + 1 := by
    rw [Nat.succ_mul, hL]; ring
  rw [e, hs3]

lemma attempt_frozen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (hd : (ladderRecvState I adv r).done = true) :
    ∀ i, ladderRecvState I adv (r + i) = ladderRecvState I adv r
  | 0 => rfl
  | i + 1 => by
    obtain ⟨inbox, hs⟩ := ladderRecvState_succ' I adv (r + i)
    rw [← Nat.add_assoc, hs, attempt_frozen I adv r hd i, recv_done _ _ _ _ hd]

end Attempt

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Bnd
variable {n k : ℕ}

/-- The receiver's state at an attempt boundary. -/
def Bnd (M : ℕ) (S : LadderReceiver n k) : Prop :=
  S.P.Nodup ∧ (S.done = true → S.groups = []) ∧
  (S.done = false → S.groups.flatten = S.P ∧
    S.bisect = S.groups.map (fun g => initialReceiver S.A (virtualSenders g S.d)) ∧
    S.A.card < M ∧ S.d ≤ M - S.A.card)

lemma bnd_startAttempt (M s : ℕ) (X : LadderReceiver n k) (hP : X.P.Nodup) (hd : X.done = false) :
    Bnd M (startAttempt M s X) := by
  unfold startAttempt
  split_ifs with h
  · exact ⟨hP, fun _ => rfl, fun h' => by simp at h'⟩
  · refine ⟨hP, fun h' => by simp [hd] at h', fun _ => ⟨flatten_toChunks _ _, rfl, by dsimp only; omega, ?_⟩⟩
    exact min_le_right _ _

lemma startAttempt_F (M s : ℕ) (X : LadderReceiver n k) : (startAttempt M s X).F = X.F := by
  unfold startAttempt; split_ifs <;> rfl
lemma startAttempt_A (M s : ℕ) (X : LadderReceiver n k) : (startAttempt M s X).A = X.A := by
  unfold startAttempt; split_ifs <;> rfl
lemma startAttempt_query (M s : ℕ) (X : LadderReceiver n k) :
    (startAttempt M s X).query = X.query := by
  unfold startAttempt; split_ifs <;> rfl

lemma finishBisect_P_nodup (S : LadderReceiver n k) (h : S.P.Nodup) : (finishBisect S).P.Nodup := by
  unfold finishBisect; exact h.filter _
lemma finishBisect_done (S : LadderReceiver n k) : (finishBisect S).done = S.done := rfl
lemma collectData_P_nodup (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : S.P.Nodup) : (collectData S inbox).P.Nodup := by
  unfold collectData; exact h.filter _
lemma collectData_done (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    (collectData S inbox).done = S.done := rfl

lemma bnd_all (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (hP : I.P.Nodup) :
    ∀ a, a * attemptLength k ≤ ladderE k → Bnd I.M (ladderRecvState I adv (a * attemptLength k))
  | 0, _ => by
    rw [Nat.zero_mul, ladderRecvState_zero]
    exact bnd_startAttempt _ _ _ hP rfl
  | a + 1, ha => by
    have ih := bnd_all I adv hP a (by rw [Nat.succ_mul] at ha; omega)
    by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
    · have := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
      rw [Nat.succ_mul, this]; exact ih
    · have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
      obtain ⟨-, hb, -⟩ := ih.2.2 hd'
      obtain ⟨msgs, inbox, he⟩ := attempt_end I adv a ha hd' hb
      rw [he]
      apply bnd_startAttempt
      · exact collectData_P_nodup _ _ (finishBisect_P_nodup _ (by simpa using ih.1))
      · rw [collectData_done, finishBisect_done]; simpa using hd'

end Bnd

end EfronBroadcast.Main


namespace EfronBroadcast.Main

lemma findSome_group {β γ : Type} [DecidableEq β] (G : List β → Option γ) (y : β) :
    ∀ l : List (List β), l.flatten.Nodup → ∀ g ∈ l, y ∈ g →
      l.findSome? (fun h => if y ∈ h then G h else none) = G g
  | [], _, g, hg, _ => by simp at hg
  | h :: t, hnd, g, hg, hy => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp hg with rfl | hgt
    · rw [if_pos hy]
      rcases hG : G g with _ | c
      · simp only
        rw [List.findSome?_eq_none_iff]
        intro h' hh'
        have : y ∉ h' := by
          intro hy'
          exact hnd.2.2 y hy y (List.mem_flatten.mpr ⟨h', hh', hy'⟩) rfl
        simp [this]
      · rfl
    · have hyh : y ∉ h := by
        intro hy'
        exact hnd.2.2 y hy' y (List.mem_flatten.mpr ⟨g, hgt, hy⟩) rfl
      rw [if_neg hyh]
      exact findSome_group G y t hnd.2.1 g hgt hy

lemma groupLeaf_eq {n k : ℕ} (S : LadderReceiver n k) (f : List (Party n) → BisectReceiver (Party n × ℕ))
    (hb : S.bisect = S.groups.map f) (hnd : S.groups.flatten.Nodup) (g : List (Party n))
    (hg : g ∈ S.groups) (x : Party n × ℕ) (hx : x.1 ∈ g) :
    groupLeaf S x = (leafOutput (virtualSenders g S.d) (f g) x : Option (Fin (2 ^ k))).filter
      (fun v => decide (v.val < n)) := by
  unfold groupLeaf
  rw [hb, zip_map_self, List.findSome?_map]
  exact findSome_group (fun g => (leafOutput (virtualSenders g S.d) (f g) x :
    Option (Fin (2 ^ k))).filter (fun v => decide (v.val < n))) x.1 S.groups hnd g hg hx

lemma mem_virtualSenders {n : ℕ} (g : List (Party n)) (d : ℕ) (x : Party n × ℕ) :
    x ∈ virtualSenders g d ↔ x.1 ∈ g ∧ x.2 < d := by
  obtain ⟨p, e⟩ := x
  simp [virtualSenders]

lemma virtualSenders_nodup {n : ℕ} (g : List (Party n)) (d : ℕ) (hg : g.Nodup) :
    (virtualSenders g d).Nodup := by
  unfold virtualSenders
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
  refine hg.imp ?_
  intro p p' hne
  rw [Function.onFun, List.disjoint_left]
  intro x h1 h2
  simp only [List.mem_map, List.mem_range] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, h⟩ := h2
  exact hne (congrArg Prod.fst h).symm

lemma eq_of_length_le_one {α : Type} {l : List α} (hl : l.length ≤ 1) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) : x = y := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hy; rw [hx, hy]
  · simp at hl

/-- Leaf facts in one group: Claim 17 for `k ≥ 1`, and trivially for `k = 0`. -/
lemma group_leaf_facts {k : ℕ} (A : Finset (Fin (2 ^ k))) (V : List (Party (2 ^ k) × ℕ))
    (msgs : ℕ → Party (2 ^ k) × ℕ → List BisectMessage) (hV : V.Nodup)
    (hk : 1 ≤ k ∨ (V.length ≤ 1 ∧ A = ∅)) (x y : Party (2 ^ k) × ℕ) (v : Fin (2 ^ k))
    (hx : leafOutput V (iterB A V msgs k) x = some v)
    (hy : leafOutput V (iterB A V msgs k) y = some v) : x = y ∧ v ∉ A := by
  rcases hk with hk | ⟨hl, hA⟩
  · exact iterB_leaf k hk A V msgs hV x y v hx hy
  · have mx : x ∈ V := by
      simp only [leafOutput] at hx; split_ifs at hx with hc; exact hc.1
    have my : y ∈ V := by
      simp only [leafOutput] at hy; split_ifs at hy with hc; exact hc.1
    exact ⟨eq_of_length_le_one hl mx my, by simp [hA]⟩

section Finish
variable {n k : ℕ}

lemma finishBisect_spec (S : LadderReceiver n k) (p : Party n) (hp : p ∈ S.P)
    (hpF : p ∉ (finishBisect S).F) :
    p ∈ (finishBisect S).P ∧ ∀ e < S.d, groupLeaf S (p, e) ≠ none := by
  have key : ¬ ∃ e < S.d, groupLeaf S (p, e) = none := by
    intro hc; apply hpF
    unfold finishBisect
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    exact Or.inr ⟨hp, hc⟩
  refine ⟨?_, fun e he hn => key ⟨e, he, hn⟩⟩
  unfold finishBisect at hpF ⊢
  refine List.mem_filter.mpr ⟨hp, ?_⟩
  simp only [decide_eq_true_eq]
  exact hpF

lemma finishBisect_F_sup (S : LadderReceiver n k) : S.F ⊆ (finishBisect S).F := by
  unfold finishBisect; exact Finset.subset_union_left

lemma finishBisect_query (S : LadderReceiver n k) (p : Party n) :
    (finishBisect S).query p = (Finset.range S.d).biUnion (fun e => (groupLeaf S (p, e)).toFinset) :=
  rfl

lemma finishBisect_A (S : LadderReceiver n k) : (finishBisect S).A = S.A := rfl

lemma collectData_spec (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    S.F ⊆ (collectData S inbox).F ∧
    ∀ p ∈ S.P, p ∉ (collectData S inbox).F →
      (S.query p).filter (fun v => v.val < n) ⊆ (collectData S inbox).A := by
  refine ⟨by unfold collectData; exact Finset.subset_union_left, ?_⟩
  intro p hp hpF v hv
  unfold collectData at hpF ⊢
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or, not_and,
    not_not] at hpF
  have hrec := hpF.2 hp
  simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨p, hp, S.query p, hrec, hv⟩

end Finish

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Bnd2
variable {n k : ℕ}

/-- Attempt-boundary facts, with the scale of the attempt. -/
def Bnd2 (M s : ℕ) (S : LadderReceiver n k) : Prop :=
  S.P.Nodup ∧ (S.done = true → M ≤ S.A.card) ∧
  (S.done = false → S.bisect = S.groups.map (fun g => initialReceiver S.A (virtualSenders g S.d)) ∧
    S.d = min (2 ^ s) (M - S.A.card))

lemma bnd2_startAttempt (M s : ℕ) (X : LadderReceiver n k) (hP : X.P.Nodup) (hd : X.done = false) :
    Bnd2 M s (startAttempt M s X) := by
  unfold startAttempt
  split_ifs with h
  · exact ⟨hP, fun _ => h, fun h' => by simp at h'⟩
  · exact ⟨hP, fun h' => by simp [hd] at h', fun _ => ⟨rfl, rfl⟩⟩

lemma roundScale_boundary (a : ℕ) : roundScale k (a * attemptLength k) = a / attemptsPerScale k := by
  unfold roundScale roundAttempt
  rw [Nat.mul_div_cancel _ (by unfold attemptLength; omega)]

lemma bnd2_all (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (hP : I.P.Nodup) :
    ∀ a, a * attemptLength k ≤ ladderE k →
      Bnd2 I.M (a / attemptsPerScale k) (ladderRecvState I adv (a * attemptLength k))
  | 0, _ => by
    rw [Nat.zero_mul, ladderRecvState_zero, Nat.zero_div]
    exact bnd2_startAttempt _ _ _ hP rfl
  | a + 1, ha => by
    have ih := bnd2_all I adv hP a (by rw [Nat.succ_mul] at ha; omega)
    by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
    · have := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
      rw [Nat.succ_mul, this]
      exact ⟨ih.1, ih.2.1, fun h' => by simp [hd] at h'⟩
    · have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
      obtain ⟨hb, -⟩ := ih.2.2 hd'
      obtain ⟨msgs, inbox, he⟩ := attempt_end I adv a ha hd' hb
      rw [he, roundScale_boundary]
      apply bnd2_startAttempt
      · exact collectData_P_nodup _ _ (finishBisect_P_nodup _ ih.1)
      · rw [collectData_done, finishBisect_done]; exact hd'

/-- One receiver step only grows `A` and `F`, and a sender leaves `P` only into `F`. -/
def StepMono (S S' : LadderReceiver n k) : Prop :=
  S.A ⊆ S'.A ∧ S.F ⊆ S'.F ∧ ∀ p ∈ S.P, p ∈ S'.P ∨ p ∈ S'.F

lemma stepMono_refl (S : LadderReceiver n k) : StepMono S S :=
  ⟨subset_rfl, subset_rfl, fun _ h => Or.inl h⟩

lemma stepMono_trans {S S' S'' : LadderReceiver n k} (h1 : StepMono S S') (h2 : StepMono S' S'') :
    StepMono S S'' := by
  refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun p hp => ?_⟩
  rcases h1.2.2 p hp with h | h
  · exact h2.2.2 p h
  · exact Or.inr (h2.2.1 h)

lemma stepMono_startAttempt (M s : ℕ) (S : LadderReceiver n k) : StepMono S (startAttempt M s S) := by
  unfold startAttempt; split_ifs <;> exact stepMono_refl _

lemma stepMono_moveGroups (h : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    StepMono S (moveGroups h S inbox) := by
  unfold moveGroups; exact stepMono_refl _

lemma stepMono_finishBisect (S : LadderReceiver n k) : StepMono S (finishBisect S) := by
  refine ⟨subset_rfl, finishBisect_F_sup S, fun p hp => ?_⟩
  by_cases hF : p ∈ (finishBisect S).F
  · exact Or.inr hF
  · left
    unfold finishBisect at hF ⊢
    refine List.mem_filter.mpr ⟨hp, ?_⟩
    simp only [decide_eq_true_eq]; exact hF

lemma stepMono_collectData (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    StepMono S (collectData S inbox) := by
  refine ⟨by unfold collectData; exact Finset.subset_union_left, (collectData_spec S inbox).1,
    fun p hp => ?_⟩
  by_cases hF : p ∈ (collectData S inbox).F
  · exact Or.inr hF
  · left
    unfold collectData at hF ⊢
    refine List.mem_filter.mpr ⟨hp, ?_⟩
    simp only [decide_eq_true_eq]; exact hF

lemma stepMono_ite {c : Prop} {_ : Decidable c} {S A B : LadderReceiver n k}
    (ha : StepMono S A) (hb : StepMono S B) : StepMono S (if c then A else B) := by
  split <;> assumption

lemma stepMono_recv (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) : StepMono S (ladderReceiverRecv cfg r S inbox) := by
  unfold ladderReceiverRecv
  have h1 : ∀ (c : Prop) (_ : Decidable c) (h : ℕ),
      StepMono S (if c then moveGroups h S inbox else S) := fun c _ h =>
    stepMono_ite (stepMono_moveGroups _ _ _) (stepMono_refl _)
  have h2 : ∀ (S₁ : LadderReceiver n k), StepMono S S₁ → ∀ (c : Prop) (_ : Decidable c),
      StepMono S (if c then finishBisect S₁ else S₁) := fun S₁ hS c _ =>
    stepMono_ite (stepMono_trans hS (stepMono_finishBisect _)) hS
  apply stepMono_ite (stepMono_refl _)
  apply stepMono_ite
  · exact stepMono_trans (stepMono_trans (h2 _ (h1 _ _ _) _ _) (stepMono_collectData _ _))
      (stepMono_startAttempt _ _ _)
  · exact h2 _ (h1 _ _ _) _ _

lemma stepMono_rounds (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∀ i, StepMono (ladderRecvState I adv r) (ladderRecvState I adv (r + i))
  | 0 => stepMono_refl _
  | i + 1 => by
    obtain ⟨inbox, hs⟩ := ladderRecvState_succ' I adv (r + i)
    rw [← Nat.add_assoc, hs]
    exact stepMono_trans (stepMono_rounds I adv r i) (stepMono_recv _ _ _ _)

lemma cover_rounds (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∀ p ∈ I.P, p ∈ (ladderRecvState I adv r).P ∨ p ∈ (ladderRecvState I adv r).F := by
  intro p hp
  have h0 : p ∈ (ladderRecvState I adv 0).P := by
    rw [ladderRecvState_zero]; unfold startAttempt; split_ifs <;> exact hp
  have := (stepMono_rounds I adv 0 r).2.2 p h0
  simpa using this

end Bnd2

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Concrete
variable {n k : ℕ}

/-- The local states of the whole execution, and the inbox of `x` at the end of round `r`. -/
noncomputable abbrev gS (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    Party n → LadderLocal n k :=
  globalState (ladderMachine I) adv r

noncomputable abbrev inboxAt (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) (x : Party n) : List (Party n × LadderMsg n k) :=
  delivered (ladderMachine I) adv (gS I adv r) r x

lemma recvState_succ_eq (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ladderRecvState I adv (r + 1) =
      ladderReceiverRecv I.toLadderConfig r (ladderRecvState I adv r) (inboxAt I adv r I.q) := rfl

lemma senderState_succ_eq (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (x : Party n) : (gS I adv (r + 1) x).sender =
      ladderSenderRecv I.toLadderConfig x r (gS I adv r x).sender (inboxAt I adv r x) := rfl

lemma recvState_eq (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ladderRecvState I adv r = (gS I adv r I.q).receiver := rfl

/-- The counts delivered for each virtual sender, as `moveGroups` reads them. -/
noncomputable def cntOf (inbox : List (Party n × LadderMsg n k)) :
    Party n × ℕ → List BisectMessage := fun x =>
  inbox.filterMap (fun e => match e.2 with
    | .bisect e' m => if e.1 = x.1 ∧ e' = x.2 then some m else none
    | _ => none)

lemma moveGroups_eq (h : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (f : List (Party n) → BisectReceiver (Party n × ℕ)) (hb : S.bisect = S.groups.map f) :
    moveGroups h S inbox = withBisect S (S.groups.map (fun g =>
      receiverMove h S.A (virtualSenders g S.d) (f g) (cntOf inbox))) := by
  unfold moveGroups
  rw [hb, zip_map_self]
  simp only [List.map_map]
  rfl

/-- The Bisect counts of attempt `a`: layer `i` is read at the end of round `aL + 2(i+1)`. -/
noncomputable def amsgs (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ) :
    ℕ → Party n × ℕ → List BisectMessage :=
  fun i => cntOf (inboxAt I adv (a * attemptLength k + 2 * (i + 1)) I.q)

/-- The receiver's Bisect state in attempt `a` after `h` layers. -/
noncomputable def aU (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a h : ℕ) :
    LadderReceiver n k :=
  withBisect (ladderRecvState I adv (a * attemptLength k))
    ((ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
      iterB (ladderRecvState I adv (a * attemptLength k)).A
        (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d) (amsgs I adv a) h))

lemma attempt_pre' (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ)
    (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d))) :
    ∀ j ≤ 2 * k, ladderRecvState I adv (a * attemptLength k + j) = aU I adv a ((j - 1) / 2) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.zero_sub, Nat.zero_div, aU, iterB_zero]
    rw [← hS₀, ← hb]
    rfl
  | succ j ih =>
    intro hj
    have he := ih (by omega)
    rw [Nat.add_succ, recvState_succ_eq, he]
    have hL : attemptLength k = 2 * k + 3 := rfl
    have hE : ¬ ladderE k ≤ a * attemptLength k + j := by
      have : a * attemptLength k + attemptLength k ≤ ladderE k := by
        rw [← Nat.succ_mul]; exact hsched
      omega
    have hdU : (aU I adv a ((j - 1) / 2)).done = false := by simpa [aU] using hd
    rw [recv_unfold _ _ _ _ hE hdU, roundOffset_attempt a j (by rw [hL]; omega)]
    rw [if_neg (by omega), if_neg (by omega)]
    try simp only [Nat.add_sub_cancel]
    by_cases hm : (j + 1) % 2 = 1 ∧ 1 ≤ j / 2 ∧ j / 2 ≤ k
    · rw [if_pos hm]
      rw [moveGroups_eq (j / 2) (aU I adv a ((j - 1) / 2)) _
        (fun g => iterB S₀.A (virtualSenders g S₀.d) (amsgs I adv a) ((j - 1) / 2)) rfl]
      have hj2 : j / 2 = (j - 1) / 2 + 1 := by omega
      simp only [aU, withBisect_withBisect, withBisect_groups, withBisect_A, withBisect_d]
      rw [← hS₀]
      congr 1
      apply List.map_congr_left
      intro g _
      rw [hj2, iterB_succ]
      congr 1
      show cntOf _ = cntOf _
      congr 2
      omega
    · rw [if_neg hm]
      have : j / 2 = (j - 1) / 2 := by omega
      rw [this]

lemma attempt_mid (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ)
    (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d))) :
    ladderRecvState I adv (a * attemptLength k + (2 * k + 1)) = finishBisect (aU I adv a k) ∧
    ladderRecvState I adv (a * attemptLength k + (2 * k + 2)) = finishBisect (aU I adv a k) ∧
    ladderRecvState I adv ((a + 1) * attemptLength k) =
      startAttempt I.M (roundScale k ((a + 1) * attemptLength k))
        (collectData (finishBisect (aU I adv a k))
          (inboxAt I adv (a * attemptLength k + (2 * k + 2)) I.q)) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  have hL : attemptLength k = 2 * k + 3 := rfl
  have hE : ∀ j < attemptLength k, ¬ ladderE k ≤ a * attemptLength k + j := by
    intro j hj
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  have he := attempt_pre' I adv a hsched hd hb (2 * k) le_rfl
  have hdU : ∀ h, (aU I adv a h).done = false := fun h => by simpa [aU] using hd
  have h1 : ladderRecvState I adv (a * attemptLength k + (2 * k + 1)) =
      finishBisect (aU I adv a k) := by
    rw [show a * attemptLength k + (2 * k + 1) = a * attemptLength k + 2 * k + 1 by ring,
      recvState_succ_eq, he, recv_unfold _ _ _ _ (hE _ (by omega)) (hdU _),
      roundOffset_attempt a _ (by omega), if_neg (by omega), if_pos rfl]
    by_cases hk : 1 ≤ k
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
      rw [moveGroups_eq _ (aU I adv a ((2 * k - 1) / 2)) _
        (fun g => iterB S₀.A (virtualSenders g S₀.d) (amsgs I adv a) ((2 * k - 1) / 2)) rfl]
      congr 1
      simp only [aU, withBisect_withBisect, withBisect_groups, withBisect_A, withBisect_d]
      rw [← hS₀]
      congr 1
      apply List.map_congr_left
      intro g _
      have h2 : k = (2 * k - 1) / 2 + 1 := by omega
      have h3 : (2 * k + 1 - 1) / 2 = (2 * k - 1) / 2 + 1 := by omega
      rw [h3, congrArg (iterB S₀.A (virtualSenders g S₀.d) (amsgs I adv a)) h2, iterB_succ]
      congr 1
      show cntOf _ = cntOf _
      congr 2
      omega
    · rw [if_neg (by omega)]
      have : k = 0 := by omega
      subst this
      rfl
  have hdf : (finishBisect (aU I adv a k)).done = false := by
    rw [finishBisect_done]; exact hdU k
  have h2 : ladderRecvState I adv (a * attemptLength k + (2 * k + 2)) =
      finishBisect (aU I adv a k) := by
    rw [show a * attemptLength k + (2 * k + 2) = a * attemptLength k + (2 * k + 1) + 1 by ring,
      recvState_succ_eq, h1, recv_unfold _ _ _ _ (hE _ (by omega)) hdf,
      roundOffset_attempt a _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨h1, h2, ?_⟩
  have e : (a + 1) * attemptLength k = a * attemptLength k + (2 * k + 2) + 1 := by
    rw [Nat.succ_mul, hL]; ring
  rw [e, recvState_succ_eq, h2, recv_unfold _ _ _ _ (hE _ (by omega)) hdf,
    roundOffset_attempt a _ (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]

end Concrete

end EfronBroadcast.Main


namespace EfronBroadcast.Main

lemma findSome_eq_of_unique {α β : Type} (f : α → Option β) (b : β) :
    ∀ l : List α, (∃ a ∈ l, f a = some b) → (∀ a ∈ l, ∀ c, f a = some c → c = b) →
      l.findSome? f = some b
  | [], ⟨a, ha, _⟩, _ => by simp at ha
  | x :: l, hex, hall => by
    rw [List.findSome?_cons]
    rcases hfx : f x with _ | c
    · simp only
      apply findSome_eq_of_unique f b l
      · obtain ⟨a, ha, hfa⟩ := hex
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hfx] at hfa; simp at hfa
        · exact ⟨a, ha, hfa⟩
      · exact fun a ha => hall a (List.mem_cons_of_mem _ ha)
    · simp only
      rw [hall x (List.mem_cons_self) c hfx]

section SenderSteps
variable {n k : ℕ}

/-- Node messages from the receiver to virtual sender `e`. -/
noncomputable def nodeMsgs (cfg : LadderConfig n k) (inbox : List (Party n × LadderMsg n k)) (e : ℕ) :
    List BisectMessage :=
  inbox.filterMap (fun x => match x.2 with
    | .bisect e' m => if x.1 = cfg.q ∧ e' = e then some m else none
    | _ => none)

/-- The slot test of the sender at round `r`. -/
def SameSlot (cfg : LadderConfig n k) (r : ℕ) (μ : Request n) : Prop :=
  μ.signer = cfg.q ∧ μ.tag = cfg.tag ∧ μ.s = roundScale k r ∧ μ.j = roundTry k r

lemma s_o1 (cfg : LadderConfig n k) (p : Party n) (r : ℕ) (S : LadderSender n k)
    (inbox : List (Party n × LadderMsg n k)) (hE : ¬ ladderE k ≤ r) (hret : S.returned = false)
    (ho : roundOffset k r = 1) (μ₀ : Request n)
    (hall : ∀ e ∈ inbox, e.1 = cfg.q → ∀ μ pos, e.2 = .request μ pos → μ = μ₀)
    (hex : ∃ pos, (cfg.q, LadderMsg.request μ₀ pos) ∈ inbox ∧ pos < μ₀.m ∧ μ₀.ρ[pos]? = some p)
    (hslot : SameSlot cfg r μ₀)
    (hchk : ¬ (n < μ₀.m ∨ μ₀.d < 1 ∨ min (2 ^ roundScale k r) cfg.M < μ₀.d ∨
      2 * n < 2 ^ roundScale k r * μ₀.m)) :
    ladderSenderRecv cfg p r S inbox =
      ⟨S.W, false, some μ₀, carriedRequests inbox, fun _ => [], none⟩ := by
  unfold ladderSenderRecv
  simp only [hret, hE, ho]
  simp only [false_or, Bool.false_eq_true, if_false, if_true]
  split
  · rename_i heq
    exfalso
    obtain ⟨pos, hmem, hpos, hρ⟩ := hex
    have := (List.findSome?_eq_none_iff.mp heq) _ hmem
    simp only [SameSlot] at hslot
    simp [hslot, hpos, hρ] at this
  · rename_i μ heq
    obtain ⟨e, he, hfe⟩ := List.exists_of_findSome?_eq_some heq
    have hμ : μ = μ₀ := by
      rcases e with ⟨src, m⟩
      cases m with
      | request μ' pos =>
        simp only at hfe
        split_ifs at hfe with hc
        cases hfe
        exact hall _ he hc.1 μ pos rfl
      | _ => simp at hfe
    subst hμ
    rw [if_neg hchk]

lemma s_query (cfg : LadderConfig n k) (p : Party n) (r : ℕ) (S : LadderSender n k)
    (inbox : List (Party n × LadderMsg n k)) (hE : ¬ ladderE k ≤ r) (hret : S.returned = false)
    (ho : roundOffset k r = 2 * k + 2)
    (hgood : ∀ μ' ∈ S.heard ++ carriedRequests inbox, SameSlot cfg r μ' → some μ' = S.μ)
    (L₀ : Finset (Fin (2 ^ k)))
    (hall : ∀ e ∈ inbox, e.1 = cfg.q → ∀ L, e.2 = .query L → L = L₀)
    (hex : (cfg.q, LadderMsg.query L₀) ∈ inbox)
    (hc : L₀.card = (S.μ.map Request.d).getD 0) (hsub : L₀ ⊆ S.W) :
    ladderSenderRecv cfg p r S inbox = { S with pending := some L₀ } := by
  have hbad : ¬ (roundOffset k r = 2 ∧ ∃ μ' ∈ S.heard ++ carriedRequests inbox,
      (μ'.signer = cfg.q ∧ μ'.tag = cfg.tag ∧ μ'.s = roundScale k r ∧ μ'.j = roundTry k r) ∧
        some μ' ≠ S.μ) := by
    rintro ⟨-, μ', hm, hs, hne⟩
    exact hne (hgood μ' hm hs)
  unfold ladderSenderRecv
  simp only [hret, hE]
  simp only [false_or, Bool.false_eq_true, if_false]
  rw [if_neg (by omega), if_neg hbad, if_neg (by simp [hret]), if_pos ho]
  split
  · rename_i heq
    exfalso
    have := (List.findSome?_eq_none_iff.mp heq) _ hex
    simp [hc, hsub] at this
  · rename_i L heq
    obtain ⟨e, he, hfe⟩ := List.exists_of_findSome?_eq_some heq
    rcases e with ⟨src, m⟩
    cases m with
    | query L' =>
      simp only at hfe
      split_ifs at hfe with hc'
      cases hfe
      rw [hall _ he hc'.1 L rfl, hret]
    | _ => simp at hfe

lemma s_node (cfg : LadderConfig n k) (p : Party n) (r : ℕ) (S : LadderSender n k)
    (inbox : List (Party n × LadderMsg n k)) (hE : ¬ ladderE k ≤ r) (hret : S.returned = false)
    (ho2 : roundOffset k r ≠ 2 * k + 2) (ho : roundOffset k r % 2 = 0 ∧ 4 ≤ roundOffset k r) :
    ladderSenderRecv cfg p r S inbox =
      ⟨S.W, S.returned, S.μ, S.heard, fun e => senderNode (S.node e) (nodeMsgs cfg inbox e),
        S.pending⟩ := by
  unfold ladderSenderRecv
  simp only [hret, hE]
  simp only [false_or, Bool.false_eq_true, if_false]
  have hbad : ¬ (roundOffset k r = 2 ∧ ∃ μ' ∈ S.heard ++ carriedRequests inbox,
      (μ'.signer = cfg.q ∧ μ'.tag = cfg.tag ∧ μ'.s = roundScale k r ∧ μ'.j = roundTry k r) ∧
        some μ' ≠ S.μ) := fun h => by have := h.1; omega
  rw [if_neg (by omega), if_neg hbad, if_neg (by simp [hret]), if_neg ho2, if_pos ho, hret]
  rfl

lemma s_other (cfg : LadderConfig n k) (p : Party n) (r : ℕ) (S : LadderSender n k)
    (inbox : List (Party n × LadderMsg n k)) (hE : ¬ ladderE k ≤ r) (hret : S.returned = false)
    (ho1 : roundOffset k r ≠ 1) (ho2 : roundOffset k r ≠ 2 * k + 2)
    (ho : ¬ (roundOffset k r % 2 = 0 ∧ 4 ≤ roundOffset k r))
    (hgood : ∀ μ' ∈ S.heard ++ carriedRequests inbox, SameSlot cfg r μ' → some μ' = S.μ) :
    ladderSenderRecv cfg p r S inbox = S := by
  have hbad : ¬ (roundOffset k r = 2 ∧ ∃ μ' ∈ S.heard ++ carriedRequests inbox,
      (μ'.signer = cfg.q ∧ μ'.tag = cfg.tag ∧ μ'.s = roundScale k r ∧ μ'.j = roundTry k r) ∧
        some μ' ≠ S.μ) := by
    rintro ⟨-, μ', hm, hs, hne⟩
    exact hne (hgood μ' hm hs)
  unfold ladderSenderRecv
  simp only [hret, hE]
  simp only [false_or, Bool.false_eq_true, if_false]
  rw [if_neg ho1, if_neg hbad, if_neg (by simp [hret]), if_neg ho2, if_neg ho]

end SenderSteps

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Sends
variable {n k : ℕ}

/-- The request the receiver signs in round `r`. -/
def reqOf (cfg : LadderConfig n k) (r : ℕ) (R : LadderReceiver n k) : Request n :=
  ⟨cfg.q, cfg.tag, roundScale k r, roundTry k r, R.P, R.P.length, R.d⟩

lemma recvSend_cases (cfg : LadderConfig n k) (r : ℕ) (R : LadderReceiver n k) (dst : Party n)
    (m : LadderMsg n k) (h : (dst, m) ∈ ladderReceiverSend cfg r R) :
    ¬ ladderE k ≤ r ∧ R.done = false ∧
    ((roundOffset k r = 1 ∧ dst ∈ R.P ∧ m = .request (reqOf cfg r R) (R.P.idxOf dst)) ∨
     (roundOffset k r ≠ 1 ∧ roundOffset k r = 2 * k + 2 ∧ dst ∈ R.P ∧ m = .query (R.query dst)) ∨
     (roundOffset k r ≠ 1 ∧ roundOffset k r ≠ 2 * k + 2 ∧
      roundOffset k r % 2 = 0 ∧ 4 ≤ roundOffset k r ∧
      ∃ gB ∈ R.groups.zip R.bisect, ∃ x ∈ virtualSenders gB.1 R.d, x ∉ gB.2.F ∧ dst = x.1 ∧
        m = .bisect x.2 (.node (gB.2.node x)))) := by
  unfold ladderReceiverSend at h
  simp only at h
  split_ifs at h with h0 h1 h2 h3
  · simp at h
  · have h0' : ¬ ladderE k ≤ r ∧ R.done = false := by simpa using h0
    refine ⟨h0'.1, h0'.2, Or.inl ⟨h1, ?_⟩⟩
    simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    exact ⟨hx, rfl⟩
  · have h0' : ¬ ladderE k ≤ r ∧ R.done = false := by simpa using h0
    refine ⟨h0'.1, h0'.2, Or.inr (Or.inl ⟨h1, h2, ?_⟩)⟩
    simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    exact ⟨hx, rfl⟩
  · have h0' : ¬ ladderE k ≤ r ∧ R.done = false := by simpa using h0
    refine ⟨h0'.1, h0'.2, Or.inr (Or.inr ⟨h1, h2, h3.1, h3.2, ?_⟩)⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Prod.mk.injEq] at h
    obtain ⟨gB, hgB, x, ⟨hx, hxF⟩, rfl, rfl⟩ := h
    exact ⟨gB, hgB, x, hx, hxF, rfl, rfl⟩
  · simp at h

lemma recvSend_done (cfg : LadderConfig n k) (r : ℕ) (R : LadderReceiver n k) (hd : R.done = true) :
    ladderReceiverSend cfg r R = [] := by
  unfold ladderReceiverSend; simp [hd]

lemma recvSend_request (cfg : LadderConfig n k) (r : ℕ) (R : LadderReceiver n k)
    (hE : ¬ ladderE k ≤ r) (hd : R.done = false) (ho : roundOffset k r = 1) (x : Party n)
    (hx : x ∈ R.P) :
    (x, LadderMsg.request (reqOf cfg r R) (R.P.idxOf x)) ∈ ladderReceiverSend cfg r R := by
  unfold ladderReceiverSend
  simp only [hE, hd, ho, false_or, Bool.false_eq_true, if_false, if_true]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

lemma recvSend_query (cfg : LadderConfig n k) (r : ℕ) (R : LadderReceiver n k)
    (hE : ¬ ladderE k ≤ r) (hd : R.done = false) (ho : roundOffset k r = 2 * k + 2) (x : Party n)
    (hx : x ∈ R.P) :
    (x, LadderMsg.query (R.query x)) ∈ ladderReceiverSend cfg r R := by
  unfold ladderReceiverSend
  simp only [hE, hd, ho, false_or, Bool.false_eq_true, if_false]
  rw [if_neg (by omega), if_pos trivial]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

lemma recvSend_node (cfg : LadderConfig n k) (r : ℕ) (R : LadderReceiver n k)
    (hE : ¬ ladderE k ≤ r) (hd : R.done = false) (ho1 : roundOffset k r ≠ 1)
    (ho2 : roundOffset k r ≠ 2 * k + 2) (ho : roundOffset k r % 2 = 0 ∧ 4 ≤ roundOffset k r)
    (gB : List (Party n) × BisectReceiver (Party n × ℕ)) (hgB : gB ∈ R.groups.zip R.bisect)
    (x : Party n × ℕ) (hx : x ∈ virtualSenders gB.1 R.d) (hxF : x ∉ gB.2.F) :
    (x.1, LadderMsg.bisect x.2 (.node (gB.2.node x))) ∈ ladderReceiverSend cfg r R := by
  unfold ladderReceiverSend
  simp only [hE, hd, false_or, Bool.false_eq_true, if_false]
  rw [if_neg ho1, if_neg ho2, if_pos ho]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨gB, hgB, x, ⟨hx, hxF⟩, rfl⟩

lemma sendSend_cases (cfg : LadderConfig n k) (x : Party n) (r : ℕ) (T : LadderSender n k)
    (dst : Party n) (m : LadderMsg n k) (h : (dst, m) ∈ ladderSenderSend cfg x r T) :
    ¬ ladderE k ≤ r ∧ T.returned = false ∧ ∃ μ, T.μ = some μ ∧
    ((roundOffset k r = 2 ∧ m = .compare μ) ∨
     (dst = cfg.q ∧ roundOffset k r ≠ 2 ∧ roundOffset k r % 2 = 1 ∧
       1 ≤ (roundOffset k r - 1) / 2 ∧ (roundOffset k r - 1) / 2 ≤ k ∧
       ∃ e < μ.d, m = .bisect e (honestCount T.W (T.node e))) ∨
     (dst = cfg.q ∧ roundOffset k r = 2 * k + 3 ∧ ∃ L, T.pending = some L ∧ m = .data L)) := by
  unfold ladderSenderSend at h
  simp only at h
  split_ifs at h with h0 h1 h2 h3
  · simp at h
  · have h0' : ¬ ladderE k ≤ r ∧ T.returned = false := by simpa using h0
    refine ⟨h0'.1, h0'.2, ?_⟩
    rcases hμ : T.μ with _ | μ
    · rw [hμ] at h; simp at h
    · rw [hμ] at h
      simp only [List.mem_map, List.mem_filter, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      exact ⟨μ, rfl, Or.inl ⟨h1, rfl⟩⟩
  · have h0' : ¬ ladderE k ≤ r ∧ T.returned = false := by simpa using h0
    refine ⟨h0'.1, h0'.2, ?_⟩
    rcases hμ : T.μ with _ | μ
    · rw [hμ] at h; simp at h
    · rw [hμ] at h
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨e, he, rfl, rfl⟩ := h
      exact ⟨μ, rfl, Or.inr (Or.inl ⟨rfl, h1, h2.1, h2.2.1, h2.2.2, e, he, rfl⟩)⟩
  · have h0' : ¬ ladderE k ≤ r ∧ T.returned = false := by simpa using h0
    refine ⟨h0'.1, h0'.2, ?_⟩
    rcases hμ : T.μ with _ | μ
    · rw [hμ] at h; simp at h
    · rw [hμ] at h
      rcases hL : T.pending with _ | L
      · rw [hL] at h; simp at h
      · rw [hL] at h
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨μ, rfl, Or.inr (Or.inr ⟨rfl, h3, L, rfl, rfl⟩)⟩
  · rcases hμ : T.μ with _ | μ <;> rw [hμ] at h <;> simp at h

lemma sendSend_count (cfg : LadderConfig n k) (x : Party n) (r : ℕ) (T : LadderSender n k)
    (hE : ¬ ladderE k ≤ r) (hret : T.returned = false) (μ : Request n) (hμ : T.μ = some μ)
    (ho : roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧ (roundOffset k r - 1) / 2 ≤ k)
    (e : ℕ) (he : e < μ.d) :
    (cfg.q, LadderMsg.bisect e (honestCount T.W (T.node e))) ∈ ladderSenderSend cfg x r T := by
  unfold ladderSenderSend
  simp only [hE, hret, false_or, Bool.false_eq_true, if_false]
  rw [hμ]
  simp only
  rw [if_neg (by omega), if_pos ho]
  simp only [List.mem_map, List.mem_range]
  exact ⟨e, he, rfl⟩

lemma sendSend_data (cfg : LadderConfig n k) (x : Party n) (r : ℕ) (T : LadderSender n k)
    (hE : ¬ ladderE k ≤ r) (hret : T.returned = false) (μ : Request n) (hμ : T.μ = some μ)
    (ho : roundOffset k r = 2 * k + 3) (L : Finset (Fin (2 ^ k))) (hL : T.pending = some L) :
    (cfg.q, LadderMsg.data L) ∈ ladderSenderSend cfg x r T := by
  unfold ladderSenderSend
  simp only [hE, hret, false_or, Bool.false_eq_true, if_false]
  rw [hμ]
  simp only
  rw [if_neg (by omega), if_neg (by omega), if_pos ho, hL]
  simp

end Sends

section Net
variable {n : ℕ} {Msg State : Type} (m : Machine n Msg State) (adv : NetAdversary n Msg)

lemma mem_delivered (g : Party n → State) (r : ℕ) (dst : Party n) (e : Party n × Msg) :
    e ∈ delivered m adv g r dst ↔ (dst, e.2) ∈ outgoing m adv g r e.1 := by
  unfold delivered
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨src, ⟨d, m'⟩, ⟨hm, hd⟩, rfl⟩
    simp only at hd ⊢
    subst hd; exact hm
  · intro h
    exact ⟨e.1, (dst, e.2), ⟨h, rfl⟩, rfl⟩

lemma outgoing_honest (g : Party n → State) (r : ℕ) (src : Party n)
    (h : ¬ IsCorruptAt adv.corruptions r src) :
    outgoing m adv g r src = m.send r src (g src) := by
  unfold outgoing; rw [if_neg h]

lemma outgoing_corrupt (g : Party n → State) (r : ℕ) (src : Party n)
    (h : IsCorruptAt adv.corruptions r src) :
    outgoing m adv g r src = adv.sends r src := by
  unfold outgoing; rw [if_pos h]

end Net

end EfronBroadcast.Main

namespace EfronBroadcast.Main
variable {n k : ℕ}

section Genuine
variable {n k : ℕ}

lemma sender_mu (cfg : LadderConfig n k) (x : Party n) (r : ℕ) (S : LadderSender n k)
    (inbox : List (Party n × LadderMsg n k)) :
    (ladderSenderRecv cfg x r S inbox).μ = S.μ ∨
      ∃ μ, (ladderSenderRecv cfg x r S inbox).μ = some μ ∧
        ∃ e ∈ inbox, e.1 = cfg.q ∧ ∃ pos, e.2 = .request μ pos := by
  unfold ladderSenderRecv
  simp only
  split_ifs
  all_goals try (left; rfl)
  · split
    · left; rfl
    · rename_i μ heq
      split_ifs
      · left; rfl
      · right
        refine ⟨μ, rfl, ?_⟩
        obtain ⟨e, he, hfe⟩ := List.exists_of_findSome?_eq_some heq
        rcases e with ⟨src, m⟩
        cases m with
        | request μ' pos =>
          simp only at hfe
          split_ifs at hfe with hc
          cases hfe
          exact ⟨_, he, hc.1, pos, rfl⟩
        | _ => simp at hfe
  all_goals (split <;> (left; rfl))

/-- A request the (correct) receiver actually signed. -/
def Gen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (μ : Request n) : Prop :=
  ∃ r0, ¬ ladderE k ≤ r0 ∧ roundOffset k r0 = 1 ∧ (ladderRecvState I adv r0).done = false ∧
    μ = reqOf I.toLadderConfig r0 (ladderRecvState I adv r0)

lemma inactive_done (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (x : Party n)
    (hx : x ≠ I.q) : ∀ r, (gS I adv r x).receiver.done = true
  | 0 => by
    simp [gS, globalState, ladderMachine, ladderLocalInit, hx]
  | r + 1 => by
    show (ladderReceiverRecv I.toLadderConfig r (gS I adv r x).receiver (inboxAt I adv r x)).done = true
    rw [recv_done _ _ _ _ (inactive_done I adv x hx r)]
    exact inactive_done I adv x hx r

lemma send_eq (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (src : Party n) (h : ¬ IsCorruptAt adv.corruptions r src) :
    outgoing (ladderMachine I) adv (gS I adv r) r src =
      ladderReceiverSend I.toLadderConfig r (gS I adv r src).receiver ++
        ladderSenderSend I.toLadderConfig src r (gS I adv r src).sender := by
  rw [outgoing_honest _ _ _ _ _ h]; rfl

/-- The receiver's own messages to `dst` from `src`: only the receiver `q` sends any. -/
lemma recvSend_src (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (src dst : Party n) (m : LadderMsg n k)
    (h : (dst, m) ∈ ladderReceiverSend I.toLadderConfig r (gS I adv r src).receiver) :
    src = I.q := by
  by_contra hne
  rw [recvSend_done _ _ _ (inactive_done I adv src hne r)] at h
  simp at h

lemma sender_gen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (hq : IsCorrect adv.corruptions I.q) :
    ∀ r x μ, (gS I adv r x).sender.μ = some μ → Gen I adv μ
  | 0 => by
    intro x μ h
    simp [gS, globalState, ladderMachine, ladderLocalInit] at h
  | r + 1 => by
    intro x μ h
    rw [senderState_succ_eq] at h
    rcases sender_mu I.toLadderConfig x r _ (inboxAt I adv r x) with h1 | ⟨μ', h1, e, he, heq, pos, hm⟩
    · rw [h1] at h; exact sender_gen I adv hq r x μ h
    · rw [h1] at h
      cases h
      rw [inboxAt, mem_delivered] at he
      rw [heq, send_eq I adv r _ (not_corruptAt_of_correct' hq r)] at he
      rw [hm] at he
      rcases List.mem_append.mp he with hr | hs
      · obtain ⟨hE, hd, hc⟩ := recvSend_cases _ _ _ _ _ hr
        rcases hc with ⟨ho, -, hmm⟩ | ⟨-, -, -, hmm⟩ | ⟨-, -, -, -, hrest⟩
        · cases hmm
          exact ⟨r, hE, ho, hd, rfl⟩
        · cases hmm
        · obtain ⟨_, _, _, _, _, _, hmm⟩ := hrest
          cases hmm
      · obtain ⟨-, -, μ'', -, hc⟩ := sendSend_cases _ _ _ _ _ _ hs
        rcases hc with ⟨-, hmm⟩ | ⟨-, -, -, -, -, hrest⟩ | ⟨-, -, hrest⟩
        · cases hmm
        · obtain ⟨_, _, hmm⟩ := hrest
          cases hmm
        · obtain ⟨_, _, hmm⟩ := hrest
          cases hmm

/-- Every request signed by `q` that an honest role sends is genuine. -/
lemma honest_gen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (hq : IsCorrect adv.corruptions I.q) (r : ℕ) (src dst : Party n) (m : LadderMsg n k)
    (hm : (dst, m) ∈ ladderReceiverSend I.toLadderConfig r (gS I adv r src).receiver ++
        ladderSenderSend I.toLadderConfig src r (gS I adv r src).sender)
    (μ : Request n) (hs : (μ.signer, SignedBody.request μ) ∈ ladderSigs I.tag m) : Gen I adv μ := by
  rcases List.mem_append.mp hm with hr | hs'
  · have hsrc := recvSend_src I adv r src dst m hr
    subst hsrc
    obtain ⟨hE, hd, hc⟩ := recvSend_cases _ _ _ _ _ hr
    rcases hc with ⟨ho, -, hmm⟩ | ⟨-, -, -, hmm⟩ | ⟨-, -, -, -, hrest⟩
    · rw [hmm] at hs
      simp only [ladderSigs, List.mem_singleton, Prod.mk.injEq, SignedBody.request.injEq] at hs
      rw [hs.2]
      exact ⟨r, hE, ho, hd, rfl⟩
    · rw [hmm] at hs; simp [ladderSigs] at hs
    · obtain ⟨_, _, _, _, _, _, hmm⟩ := hrest
      rw [hmm] at hs; simp [ladderSigs] at hs
  · obtain ⟨-, -, μ'', hμ, hc⟩ := sendSend_cases _ _ _ _ _ _ hs'
    rcases hc with ⟨-, hmm⟩ | ⟨-, -, -, -, -, hrest⟩ | ⟨-, -, hrest⟩
    · rw [hmm] at hs
      simp only [ladderSigs, List.mem_singleton, Prod.mk.injEq, SignedBody.request.injEq] at hs
      rw [hs.2]
      exact sender_gen I adv hq r src μ'' hμ
    · obtain ⟨_, _, hmm⟩ := hrest
      rw [hmm] at hs; simp [ladderSigs] at hs
    · obtain ⟨_, _, hmm⟩ := hrest
      rw [hmm] at hs
      simp only [ladderSigs] at hs
      split at hs
      · simp only [List.mem_map] at hs
        obtain ⟨_, _, h⟩ := hs
        simp at h
      · simp at hs

/-- Every request signed by `q` that anyone delivers is genuine (Unforgeable). -/
lemma delivered_gen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (hq : IsCorrect adv.corruptions I.q)
    (hunf : Unforgeable (ladderMachine I) adv (ladderSigs I.tag)) (r : ℕ) (dst : Party n)
    (e : Party n × LadderMsg n k) (he : e ∈ inboxAt I adv r dst) (μ : Request n)
    (hsg : μ.signer = I.q) (hs : (μ.signer, SignedBody.request μ) ∈ ladderSigs I.tag e.2) :
    Gen I adv μ := by
  rw [inboxAt, mem_delivered] at he
  by_cases hc : IsCorruptAt adv.corruptions r e.1
  · rw [outgoing_corrupt _ _ _ _ _ hc] at he
    rcases hunf r e.1 hc (dst, e.2) he _ hs with hq' | ⟨r', -, src, dst', m', hsrc, hm', hs', -⟩
    · exact absurd (by rw [← hsg]; exact hq') (not_corruptAt_of_correct' hq r)
    · unfold sentAt at hm'
      rw [send_eq I adv r' src hsrc] at hm'
      exact honest_gen I adv hq r' src dst' m' hm' μ hs'
  · rw [send_eq I adv r _ hc] at he
    exact honest_gen I adv hq r e.1 dst e.2 he μ hs

/-- A genuine request in the slot of attempt `a` is that attempt's request. -/
lemma gen_slot (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (μ : Request n)
    (hg : Gen I adv μ) (a j : ℕ) (hj : j < attemptLength k)
    (hs : μ.s = roundScale k (a * attemptLength k + j))
    (ht : μ.j = roundTry k (a * attemptLength k + j)) :
    μ = reqOf I.toLadderConfig (a * attemptLength k) (ladderRecvState I adv (a * attemptLength k)) := by
  obtain ⟨r0, -, ho, -, rfl⟩ := hg
  have hL : 0 < attemptLength k := by unfold attemptLength; omega
  have hR : 0 < attemptsPerScale k := by unfold attemptsPerScale; omega
  have hA : roundAttempt k (a * attemptLength k + j) = a := by
    unfold roundAttempt
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj, Nat.zero_add]
  simp only [reqOf] at hs ht
  have hs' : roundAttempt k r0 / attemptsPerScale k = a / attemptsPerScale k := by
    have := hs; unfold roundScale at this; rw [hA] at this; exact this
  have ht' : roundAttempt k r0 % attemptsPerScale k = a % attemptsPerScale k := by
    have := ht; unfold roundTry at this; rw [hA] at this; omega
  have hA0 : roundAttempt k r0 = a := by
    rw [← Nat.div_add_mod (roundAttempt k r0) (attemptsPerScale k), hs', ht',
      Nat.div_add_mod]
  have hr0 : r0 = a * attemptLength k := by
    have h1 : r0 % attemptLength k = 0 := by unfold roundOffset at ho; omega
    have h2 := Nat.div_add_mod r0 (attemptLength k)
    unfold roundAttempt at hA0
    rw [hA0, h1] at h2
    rw [← h2]; ring
  rw [hr0]

end Genuine

end EfronBroadcast.Main


namespace EfronBroadcast.Main

/-- Honest counts of a sender with values `W` at node `σ`. -/
noncomputable def honestPair {N : ℕ} (W : Finset (Fin N)) (σ : List Bool) : ℕ × ℕ :=
  (((interval (σ ++ [false])) ∩ W).card, ((interval (σ ++ [true])) ∩ W).card)

lemma firstCount_honest {N : ℕ} (W : Finset (Fin N)) (σ : List Bool) :
    firstCount [honestCount W σ] = some (honestPair W σ) := by
  simp [firstCount, honestCount, honestPair]

/-- Bisect validity (Claim 18) for one honest sender of an `iterB` run. -/
lemma iterB_valid {X : Type} [DecidableEq X] (k : ℕ) (A : Finset (Fin (2 ^ k))) (V : List X)
    (hV : V.Nodup) (msgs : ℕ → X → List BisectMessage) (x : X) (hx : x ∈ V)
    (W : Finset (Fin (2 ^ k))) (hW0 : A.card + V.length ≤ W.card) :
    ∀ h ≤ k, (∀ i < h, firstCount (msgs i x) = some (honestPair W ((iterB A V msgs i).node x))) →
      x ∉ (iterB A V msgs h).F ∧
      (iterB A V msgs h).weight x ≤ ((interval ((iterB A V msgs h).node x)) ∩ W).card := by
  intro h
  induction h with
  | zero =>
    intro _ _
    rw [iterB_zero]
    refine ⟨by simp [initialReceiver], ?_⟩
    simpa [initialReceiver, interval_nil] using hW0
  | succ h ih =>
    intro hk hmsg
    obtain ⟨hF0, hw0⟩ := ih (by omega) (fun i hi => hmsg i (by omega))
    set S := iterB A V msgs h with hS
    set σ := S.node x with hσ
    have hlen : σ.length = h := iterB_len A V msgs h x hx hF0
    have hfc : firstCount (msgs h x) = some (honestPair W σ) := hmsg h (by omega)
    have hcardc : ∀ b : Bool, ((interval (n := 2 ^ k) (σ ++ [b])) ∩ W).card ≤
        2 ^ k / 2 ^ (h + 1) := by
      intro b
      refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
      rw [interval_card k (σ ++ [b]) (by simp; omega), Nat.pow_div (by omega) (by norm_num)]
      simp [hlen]
    have hsplit := interval_split_card σ W
    rw [iterB_succ]
    set R := receiverMove (h + 1) A V S (msgs h) with hR
    have hpR : x ∉ R.F := by
      rw [(receiverMove_spec (h + 1) A V S (msgs h)).1]
      simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
        not_and]
      refine ⟨hF0, fun _ => ?_⟩
      rw [hfc]
      simp only [honestPair, not_or, not_lt]
      exact ⟨hcardc false, hcardc true, by omega⟩
    have hdir := receiverMove_dir (h + 1) A V hV S (msgs h) x hx hpR
    rw [hfc] at hdir
    simp only [Option.getD_some, honestPair] at hdir
    refine ⟨hpR, ?_⟩
    rcases hdir with ⟨hn, hw⟩ | ⟨hn, hw⟩ <;> rw [hn, hw]

/-- The leaf of an honest surviving sender lies in its values. -/
lemma iterB_leaf_mem {X : Type} [DecidableEq X] (k : ℕ) (A : Finset (Fin (2 ^ k))) (V : List X)
    (hV : V.Nodup) (msgs : ℕ → X → List BisectMessage) (x : X) (hx : x ∈ V)
    (W : Finset (Fin (2 ^ k))) (hF : x ∉ (iterB A V msgs k).F)
    (hw : (iterB A V msgs k).weight x ≤ ((interval ((iterB A V msgs k).node x)) ∩ W).card) :
    ∃ v, leafOutput V (iterB A V msgs k) x = some v ∧ v ∈ W := by
  set S := iterB A V msgs k with hS
  have hlen : (S.node x).length = k := iterB_len A V msgs k x hx hF
  have hI : (interval (n := 2 ^ k) (S.node x)).card = 1 := by
    rw [interval_card k _ (by omega), hlen]; simp
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hI
  have hcnt := iterB_count A V msgs hV k x hx hF
  have hpos : 1 ≤ (V.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hF, rfl⟩⟩
  have hW1 : 1 ≤ ((interval (S.node x)) ∩ W).card := by
    rw [← hS] at hcnt; omega
  obtain ⟨w, hw'⟩ := Finset.card_pos.mp hW1
  rw [Finset.mem_inter, ha, Finset.mem_singleton] at hw'
  refine ⟨a, ?_, hw'.1 ▸ hw'.2⟩
  simp only [leafOutput]
  rw [if_pos ⟨hx, hF⟩, ha]
  simp

end EfronBroadcast.Main


namespace EfronBroadcast.Main

lemma toChunks_go_len {α : Type} (m : ℕ) (hm : 1 ≤ m) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)), acc₁.size ≤ m → (∀ g ∈ acc₂.toList, g.length ≤ m) →
    ∀ g ∈ List.toChunks.go m xs acc₁ acc₂, g.length ≤ m
  | [], acc₁, acc₂, h1, h2 => by
    intro g hg
    simp only [List.toChunks.go, Array.toList_push, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h2 g hg
    · simpa using h1
  | x :: xs, acc₁, acc₂, h1, h2 => by
    unfold List.toChunks.go
    split_ifs with hs
    · apply toChunks_go_len m hm xs
      · simp; omega
      · intro g hg
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact h2 g hg
        · simpa using h1
    · apply toChunks_go_len m hm xs
      · have : acc₁.size ≠ m := fun h => hs (beq_iff_eq.mpr h)
        simp; omega
      · exact h2

lemma toChunks_len {α : Type} (m : ℕ) (hm : 1 ≤ m) (l : List α) :
    ∀ g ∈ l.toChunks m, g.length ≤ m := by
  rcases l with _ | ⟨x, xs⟩
  · simp [List.toChunks]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.toChunks]
    exact toChunks_go_len _ (by omega) xs _ _ (by simp) (by simp)

section Boundary
variable {n k : ℕ}

lemma startAttempt_groups (M s : ℕ) (X : LadderReceiver n k)
    (hd : (startAttempt M s X).done = false) :
    1 ≤ (startAttempt M s X).d ∧
    ∀ g ∈ (startAttempt M s X).groups,
      g.length * (startAttempt M s X).d ≤ M - (startAttempt M s X).A.card := by
  unfold startAttempt at hd ⊢
  split_ifs at hd ⊢ with h
  · dsimp only
    have hD : 1 ≤ M - X.A.card := by omega
    have hd1 : 1 ≤ min (2 ^ s) (M - X.A.card) :=
      le_min (Nat.one_le_two_pow) hD
    refine ⟨hd1, fun g hg => ?_⟩
    have hq : 1 ≤ (M - X.A.card) / min (2 ^ s) (M - X.A.card) :=
      (Nat.le_div_iff_mul_le hd1).mpr (by simpa using min_le_right _ _)
    have hl := toChunks_len _ hq X.P g hg
    calc g.length * min (2 ^ s) (M - X.A.card)
        ≤ (M - X.A.card) / min (2 ^ s) (M - X.A.card) * min (2 ^ s) (M - X.A.card) :=
          Nat.mul_le_mul_right _ hl
      _ ≤ M - X.A.card := Nat.div_mul_le_self _ _

lemma boundary_form (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (hP : I.P.Nodup) :
    ∀ a, a * attemptLength k ≤ ladderE k →
      ∃ s X, ladderRecvState I adv (a * attemptLength k) = startAttempt I.M s X
  | 0, _ => by
    rw [Nat.zero_mul, ladderRecvState_zero]; exact ⟨_, _, rfl⟩
  | a + 1, ha => by
    have ha' : a * attemptLength k ≤ ladderE k := by rw [Nat.succ_mul] at ha; omega
    by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
    · have := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
      rw [Nat.succ_mul, this]
      exact boundary_form I adv hP a ha'
    · have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
      obtain ⟨-, hb, -, -⟩ := (bnd_all I adv hP a ha').2.2 hd'
      obtain ⟨msgs, inbox, he⟩ := attempt_end I adv a ha hd' hb
      rw [he]; exact ⟨_, _, rfl⟩

lemma boundary_groups (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (hP : I.P.Nodup) (a : ℕ) (ha : a * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false) :
    1 ≤ (ladderRecvState I adv (a * attemptLength k)).d ∧
    ∀ g ∈ (ladderRecvState I adv (a * attemptLength k)).groups,
      g.length * (ladderRecvState I adv (a * attemptLength k)).d ≤
        I.M - (ladderRecvState I adv (a * attemptLength k)).A.card := by
  obtain ⟨s, X, he⟩ := boundary_form I adv hP a ha
  rw [he] at hd ⊢
  exact startAttempt_groups I.M s X hd

/-- The sender never changes its values. -/
lemma senderRecv_W (cfg : LadderConfig n k) (x : Party n) (r : ℕ) (S : LadderSender n k)
    (inbox : List (Party n × LadderMsg n k)) : (ladderSenderRecv cfg x r S inbox).W = S.W := by
  unfold ladderSenderRecv
  simp only
  split_ifs <;> (try rfl) <;> (repeat' split) <;> rfl

lemma sender_W (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (x : Party n) :
    ∀ r, (gS I adv r x).sender.W = I.W x
  | 0 => rfl
  | r + 1 => by rw [senderState_succ_eq, senderRecv_W]; exact sender_W I adv x r

lemma carried_gen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (hq : IsCorrect adv.corruptions I.q)
    (hunf : Unforgeable (ladderMachine I) adv (ladderSigs I.tag)) (r : ℕ) (dst : Party n)
    (μ : Request n) (hμ : μ ∈ carriedRequests (inboxAt I adv r dst)) (hsg : μ.signer = I.q) :
    Gen I adv μ := by
  unfold carriedRequests at hμ
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hμ
  apply delivered_gen I adv hq hunf r dst e he μ hsg
  rcases e with ⟨src, m⟩
  cases m with
  | request μ' pos => simp at hfe; subst hfe; simp [ladderSigs]
  | compare μ' => simp at hfe; subst hfe; simp [ladderSigs]
  | _ => simp at hfe

end Boundary

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Helpers
variable {n k : ℕ}

lemma inbox_src (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (dst : Party n) (e : Party n × LadderMsg n k) (he : e ∈ inboxAt I adv r dst)
    (hc : ¬ IsCorruptAt adv.corruptions r e.1) :
    (dst, e.2) ∈ ladderReceiverSend I.toLadderConfig r (gS I adv r e.1).receiver ++
      ladderSenderSend I.toLadderConfig e.1 r (gS I adv r e.1).sender := by
  rw [inboxAt, mem_delivered, send_eq I adv r _ hc] at he
  exact he

lemma inbox_of_send (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (src dst : Party n) (m : LadderMsg n k) (hc : ¬ IsCorruptAt adv.corruptions r src)
    (hm : (dst, m) ∈ ladderReceiverSend I.toLadderConfig r (gS I adv r src).receiver ++
      ladderSenderSend I.toLadderConfig src r (gS I adv r src).sender) :
    (src, m) ∈ inboxAt I adv r dst := by
  rw [inboxAt, mem_delivered, send_eq I adv r _ hc]
  exact hm

lemma group_unique {α : Type} (L : List (List α)) (hL : L.flatten.Nodup) (g g' : List α)
    (hg : g ∈ L) (hg' : g' ∈ L) (x : α) (hx : x ∈ g) (hx' : x ∈ g') : g = g' := by
  by_contra hne
  have hpw := (List.nodup_flatten.mp hL).2
  have hdis : List.Disjoint g g' := by
    have hs : Std.Symm (fun a b : List α => List.Disjoint a b) := ⟨fun _ _ h => h.symm⟩
    exact hpw.forall hg hg' hne
  exact hdis hx hx'

lemma length_virtualSenders (g : List (Party n)) (d : ℕ) :
    (virtualSenders g d).length = g.length * d := by
  unfold virtualSenders
  rw [List.length_flatMap]
  simp [mul_comm]

lemma senderNode_of_unique (σ τ : List Bool) (hτ : τ = σ ++ [false] ∨ τ = σ ++ [true])
    (msgs : List BisectMessage) (hall : ∀ m ∈ msgs, m = .node τ) (hex : BisectMessage.node τ ∈ msgs) :
    senderNode σ msgs = τ := by
  unfold senderNode
  rw [findSome_eq_of_unique _ τ msgs ⟨_, hex, by simp [hτ]⟩]
  · rfl
  · intro m hm c hc
    rw [hall m hm] at hc
    simp only at hc
    split_ifs at hc
    exact (Option.some.inj hc).symm

lemma firstCount_of_unique (c : ℕ × ℕ) (msgs : List BisectMessage)
    (hall : ∀ m ∈ msgs, m = .count c.1 c.2) (hex : BisectMessage.count c.1 c.2 ∈ msgs) :
    firstCount msgs = some c := by
  unfold firstCount
  apply findSome_eq_of_unique _ c msgs ⟨_, hex, rfl⟩
  intro m hm c' hc
  rw [hall m hm] at hc
  simp only [Option.some.injEq] at hc
  rw [← hc]

lemma mem_cntOf (inbox : List (Party n × LadderMsg n k)) (x : Party n × ℕ) (m : BisectMessage) :
    m ∈ cntOf inbox x ↔ (x.1, LadderMsg.bisect x.2 m) ∈ inbox := by
  unfold cntOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨src, msg⟩, he, hf⟩
    cases msg with
    | bisect e' m' =>
      simp only at hf
      split_ifs at hf with hc
      cases hf
      rw [← hc.1, ← hc.2]; exact he
    | _ => simp at hf
  · intro h
    exact ⟨_, h, by simp⟩

lemma mem_nodeMsgs (cfg : LadderConfig n k) (inbox : List (Party n × LadderMsg n k)) (e : ℕ)
    (m : BisectMessage) :
    m ∈ nodeMsgs cfg inbox e ↔ (cfg.q, LadderMsg.bisect e m) ∈ inbox := by
  unfold nodeMsgs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨src, msg⟩, he, hf⟩
    cases msg with
    | bisect e' m' =>
      simp only at hf
      split_ifs at hf with hc
      cases hf
      rw [← hc.1, ← hc.2]; exact he
    | _ => simp at hf
  · intro h
    exact ⟨_, h, by simp⟩

lemma collectData_keep (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (p : Party n) (hpF : p ∉ S.F) (hdata : (p, LadderMsg.data (S.query p)) ∈ inbox) :
    p ∉ (collectData S inbox).F := by
  unfold collectData
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or, not_and, not_not]
  refine ⟨hpF, fun _ => ?_⟩
  exact List.mem_filterMap.mpr ⟨_, hdata, by simp⟩

end Helpers

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section AttemptSim
variable {k : ℕ}

/-- The sender `p`'s invariant at round `aL + j` of an attempt. -/
def SInv (I : LadderInstance (2 ^ k) k) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (p : Party (2 ^ k)) (a : ℕ) (g : List (Party (2 ^ k))) (j : ℕ) : Prop :=
  let S₀ := ladderRecvState I adv (a * attemptLength k)
  let T := (gS I adv (a * attemptLength k + j) p).sender
  T.returned = false ∧
  T.μ = some (reqOf I.toLadderConfig (a * attemptLength k) S₀) ∧
  T.pending = none ∧
  T.heard = carriedRequests (inboxAt I adv (a * attemptLength k) p) ∧
  (∀ e < S₀.d, T.node e =
    (iterB S₀.A (virtualSenders g S₀.d) (amsgs I adv a) ((j - 2) / 2)).node (p, e)) ∧
  (∀ i, 2 * (i + 1) < j → ∀ e < S₀.d, firstCount (amsgs I adv a i (p, e)) =
    some (honestPair (I.W p)
      ((iterB S₀.A (virtualSenders g S₀.d) (amsgs I adv a) i).node (p, e))))

variable (I : LadderInstance (2 ^ k) k) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
  (p : Party (2 ^ k)) (a : ℕ) (g : List (Party (2 ^ k)))
  (hq : IsCorrect adv.corruptions I.q) (hpc : IsCorrect adv.corruptions p)
  (hsched : (a + 1) * attemptLength k ≤ ladderE k)

include hpc hsched in
lemma count_step (i : ℕ) (hi : i < k) (hS : SInv I adv p a g (2 * (i + 1))) :
    ∀ e < (ladderRecvState I adv (a * attemptLength k)).d,
      firstCount (amsgs I adv a i (p, e)) = some (honestPair (I.W p)
        ((iterB (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d)
          (amsgs I adv a) i).node (p, e))) := by
  intro e he
  have hL : attemptLength k = 2 * k + 3 := rfl
  have ho : roundOffset k (a * attemptLength k + 2 * (i + 1)) = 2 * (i + 1) + 1 :=
    roundOffset_attempt a _ (by omega)
  have hE' : ¬ ladderE k ≤ a * attemptLength k + 2 * (i + 1) := by
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  dsimp only [SInv] at hS
  obtain ⟨hret, hμ, -, -, hnode, -⟩ := hS
  have hn := hnode e he
  rw [show (2 * (i + 1) - 2) / 2 = i by omega] at hn
  have hW := sender_W I adv p (a * attemptLength k + 2 * (i + 1))
  apply firstCount_of_unique
  · intro m hm
    rw [amsgs, mem_cntOf] at hm
    have := inbox_src I adv _ I.q _ hm (not_corruptAt_of_correct' hpc _)
    rcases List.mem_append.mp this with hr | hs
    · obtain ⟨-, -, hc⟩ := recvSend_cases _ _ _ _ _ hr
      rw [ho] at hc
      rcases hc with ⟨ho1, -⟩ | ⟨-, ho2, -⟩ | ⟨-, -, ho3, -⟩ <;> omega
    · obtain ⟨-, -, μ, hμ', hc⟩ := sendSend_cases _ _ _ _ _ _ hs
      rw [ho] at hc
      rcases hc with ⟨ho2, -⟩ | ⟨-, -, -, -, -, e', -, hm'⟩ | ⟨-, ho3, -⟩
      · omega
      · simp only [LadderMsg.bisect.injEq] at hm'
        obtain ⟨rfl, rfl⟩ := hm'

        rw [hW, hn]
        rfl
      · omega
  · rw [amsgs, mem_cntOf]
    apply inbox_of_send I adv _ p I.q _ (not_corruptAt_of_correct' hpc _)
    apply List.mem_append_right
    have h1 := sendSend_count I.toLadderConfig p _ _ hE' hret _ hμ
      (by rw [ho]; omega) e he

    rw [hW, hn] at h1
    exact h1

include hq hsched in
lemma node_step
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d)))
    (hgP : (ladderRecvState I adv (a * attemptLength k)).groups.flatten.Nodup)
    (hg : g ∈ (ladderRecvState I adv (a * attemptLength k)).groups) (hpg : p ∈ g)
    (hW0 : (ladderRecvState I adv (a * attemptLength k)).A.card +
      (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d).length ≤ (I.W p).card)
    (h : ℕ) (h1 : 1 ≤ h) (hk : h < k) (hS : SInv I adv p a g (2 * h + 1)) :
    ∀ e < (ladderRecvState I adv (a * attemptLength k)).d,
      senderNode ((gS I adv (a * attemptLength k + (2 * h + 1)) p).sender.node e)
        (nodeMsgs I.toLadderConfig (inboxAt I adv (a * attemptLength k + (2 * h + 1)) p) e) =
      (iterB (ladderRecvState I adv (a * attemptLength k)).A
        (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d)
        (amsgs I adv a) h).node (p, e) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  set V := virtualSenders g S₀.d with hV
  set f := fun g' => iterB S₀.A (virtualSenders g' S₀.d) (amsgs I adv a) h with hf
  intro e he
  have hL : attemptLength k = 2 * k + 3 := rfl
  set r := a * attemptLength k + (2 * h + 1) with hr
  have ho : roundOffset k r = 2 * h + 2 := roundOffset_attempt a _ (by omega)
  have hE' : ¬ ladderE k ≤ r := by
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  dsimp only [SInv] at hS
  obtain ⟨hret, hμ, -, -, hnode, hhon⟩ := hS
  have hgnd : g.Nodup := hgP.sublist (List.sublist_flatten_of_mem hg)
  have hVnd : V.Nodup := virtualSenders_nodup g S₀.d hgnd
  have hx : (p, e) ∈ V := (mem_virtualSenders g S₀.d (p, e)).mpr ⟨hpg, he⟩
  have hval := iterB_valid k S₀.A V hVnd (amsgs I adv a) (p, e) hx (I.W p) hW0 h (by omega)
    (fun i hi => hhon i (by omega) e he)
  have hn := hnode e he
  rw [show (2 * h + 1 - 2) / 2 = h - 1 by omega] at hn
  rw [hn]
  have hsucc : iterB S₀.A V (amsgs I adv a) h =
      receiverMove h S₀.A V (iterB S₀.A V (amsgs I adv a) (h - 1)) (amsgs I adv a (h - 1)) := by
    have : h = (h - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [iterB_succ, ← this]
  have hτ : (iterB S₀.A V (amsgs I adv a) h).node (p, e) =
      (iterB S₀.A V (amsgs I adv a) (h - 1)).node (p, e) ++ [false] ∨
      (iterB S₀.A V (amsgs I adv a) h).node (p, e) =
      (iterB S₀.A V (amsgs I adv a) (h - 1)).node (p, e) ++ [true] := by
    have hF := hval.1
    rw [hsucc] at hF ⊢
    rcases receiverMove_dir h S₀.A V hVnd _ _ (p, e) hx hF with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inl h'
    · exact Or.inr h'
  have hR : (gS I adv r I.q).receiver = aU I adv a h := by
    rw [← recvState_eq, hr, attempt_pre' I adv a hsched hd hb (2 * h + 1) (by omega),
      show (2 * h + 1 - 1) / 2 = h by omega]
  have hUb : (aU I adv a h).bisect = (aU I adv a h).groups.map f := rfl
  apply senderNode_of_unique _ _ hτ
  · intro m hm
    rw [mem_nodeMsgs] at hm
    have := inbox_src I adv r p _ hm (not_corruptAt_of_correct' hq _)
    rcases List.mem_append.mp this with hrs | hs
    · rw [hR] at hrs
      obtain ⟨-, -, hc⟩ := recvSend_cases _ _ _ _ _ hrs
      rw [ho] at hc
      rcases hc with ⟨ho1, -⟩ | ⟨-, ho2, -⟩ | ⟨-, -, -, -, gB, hgB, x, hxV, -, hdst, hm'⟩
      · omega
      · omega
      · rw [hUb, zip_map_self, List.mem_map] at hgB
        obtain ⟨g', hg', rfl⟩ := hgB
        simp only [LadderMsg.bisect.injEq] at hm'
        obtain ⟨hex2, hm''⟩ := hm'
        have hxe : x = (p, e) := Prod.ext hdst.symm hex2.symm
        subst hxe
        have hpg' : p ∈ g' := ((mem_virtualSenders g' _ _).mp hxV).1
        have := group_unique _ hgP g g' hg hg' p hpg hpg'
        subst this
        rw [hm'']
    · obtain ⟨-, -, μ, -, hc⟩ := sendSend_cases _ _ _ _ _ _ hs
      rw [ho] at hc
      rcases hc with ⟨ho2, -⟩ | ⟨-, -, ho3, -⟩ | ⟨-, ho3, -⟩ <;> omega
  · rw [mem_nodeMsgs]
    apply inbox_of_send I adv r I.q p _ (not_corruptAt_of_correct' hq _)
    apply List.mem_append_left
    rw [hR]
    have hgB : (g, f g) ∈ (aU I adv a h).groups.zip (aU I adv a h).bisect := by
      rw [hUb, zip_map_self]
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    exact recvSend_node _ _ _ hE' (by simpa [aU] using hd) (by omega) (by omega)
      (by rw [ho]; omega) _ hgB (p, e) hx hval.1

include hq in
lemma hgood_at (hunf : Unforgeable (ladderMachine I) adv (ladderSigs I.tag))
    (j : ℕ) (hj : j < attemptLength k) (T : LadderSender (2 ^ k) k)
    (hheard : T.heard = carriedRequests (inboxAt I adv (a * attemptLength k) p))
    (hμ : T.μ = some (reqOf I.toLadderConfig (a * attemptLength k)
      (ladderRecvState I adv (a * attemptLength k)))) :
    ∀ μ' ∈ T.heard ++ carriedRequests (inboxAt I adv (a * attemptLength k + j) p),
      SameSlot I.toLadderConfig (a * attemptLength k + j) μ' → some μ' = T.μ := by
  intro μ' hm hs
  rw [hμ]
  congr 1
  have hgen : Gen I adv μ' := by
    rw [hheard] at hm
    rcases List.mem_append.mp hm with h1 | h1
    · exact carried_gen I adv hq hunf _ p μ' h1 hs.1
    · exact carried_gen I adv hq hunf _ p μ' h1 hs.1
  exact gen_slot I adv μ' hgen a j hj hs.2.2.1 hs.2.2.2

include hq hpc hsched in
lemma inv_step (hunf : Unforgeable (ladderMachine I) adv (ladderSigs I.tag))
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d)))
    (hgP : (ladderRecvState I adv (a * attemptLength k)).groups.flatten.Nodup)
    (hg : g ∈ (ladderRecvState I adv (a * attemptLength k)).groups) (hpg : p ∈ g)
    (hW0 : (ladderRecvState I adv (a * attemptLength k)).A.card +
      (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d).length ≤ (I.W p).card)
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2 * k) (hS : SInv I adv p a g j) :
    SInv I adv p a g (j + 1) := by
  have hL : attemptLength k = 2 * k + 3 := rfl
  have ho : roundOffset k (a * attemptLength k + j) = j + 1 := roundOffset_attempt a _ (by omega)
  have hE' : ¬ ladderE k ≤ a * attemptLength k + j := by
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  have hSc := hS
  dsimp only [SInv] at hS ⊢
  obtain ⟨hret, hμ, hpend, hheard, hnode, hhon⟩ := hS
  rw [show a * attemptLength k + (j + 1) = a * attemptLength k + j + 1 by ring,
    senderState_succ_eq]
  by_cases hodd : j % 2 = 1 ∧ 3 ≤ j
  · -- a node round
    rw [s_node _ _ _ _ _ hE' hret (by omega) (by omega)]
    obtain ⟨h, rfl⟩ : ∃ h, j = 2 * h + 1 := ⟨j / 2, by omega⟩
    have hns := node_step I adv p a g hq hsched hd hb hgP hg hpg hW0 h (by omega) (by omega) hSc
    refine ⟨hret, hμ, hpend, hheard, fun e he => ?_, fun i hi e he => hhon i (by omega) e he⟩
    rw [show (2 * h + 1 + 1 - 2) / 2 = h by omega]
    exact hns e he
  · -- nothing happens
    rw [s_other _ _ _ _ _ hE' hret (by omega) (by omega) (by omega)
      (hgood_at I adv p a hq hunf j (by omega) _ hheard hμ)]
    refine ⟨hret, hμ, hpend, hheard, fun e he => ?_, fun i hi e he => ?_⟩
    · rw [hnode e he, show (j + 1 - 2) / 2 = (j - 2) / 2 by omega]
    · by_cases hij : 2 * (i + 1) < j
      · exact hhon i hij e he
      · have hj' : j = 2 * (i + 1) := by omega
        subst hj'
        exact count_step I adv p a g hpc hsched i (by omega) hSc e he

end AttemptSim

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section AttemptOK
variable {k : ℕ}

lemma attempt_ok (I : LadderInstance (2 ^ k) k) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (hq : IsCorrect adv.corruptions I.q)
    (hunf : Unforgeable (ladderMachine I) adv (ladderSigs I.tag))
    (hP : I.P.Nodup) (hM : I.M ≤ 2 ^ k) (p : Party (2 ^ k)) (hpc : IsCorrect adv.corruptions p)
    (hWp : I.M ≤ (I.W p).card)
    (a : ℕ) (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hpF : p ∉ (ladderRecvState I adv (a * attemptLength k)).F)
    (hpP : p ∈ (ladderRecvState I adv (a * attemptLength k)).P)
    (hret : (gS I adv (a * attemptLength k) p).sender.returned = false)
    (hload : 2 ^ roundScale k (a * attemptLength k) *
      (ladderRecvState I adv (a * attemptLength k)).P.length ≤ 2 * 2 ^ k) :
    p ∉ (ladderRecvState I adv ((a + 1) * attemptLength k)).F ∧
    (gS I adv ((a + 1) * attemptLength k) p).sender.returned = false := by
  have hL : attemptLength k = 2 * k + 3 := rfl
  have hE : ∀ j < attemptLength k, ¬ ladderE k ≤ a * attemptLength k + j := by
    intro j hj
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  have haE : a * attemptLength k ≤ ladderE k := by
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  obtain ⟨hPnd, -, hB⟩ := bnd_all I adv hP a haE
  obtain ⟨hflat, hb, hAM, hdM⟩ := hB hd
  obtain ⟨hd1, hchunk⟩ := boundary_groups I adv hP a haE hd
  have hds : (ladderRecvState I adv (a * attemptLength k)).d ≤
      2 ^ roundScale k (a * attemptLength k) := by
    have := ((bnd2_all I adv hP a haE).2.2 hd).2
    rw [roundScale_boundary, this]; exact min_le_left _ _
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  have hgP : S₀.groups.flatten.Nodup := by rw [hflat]; exact hPnd
  obtain ⟨g, hg, hpg⟩ := List.mem_flatten.mp (hflat ▸ hpP)
  have hgnd : g.Nodup := hgP.sublist (List.sublist_flatten_of_mem hg)
  set V := virtualSenders g S₀.d with hV
  have hVnd : V.Nodup := virtualSenders_nodup g S₀.d hgnd
  have hW0 : S₀.A.card + V.length ≤ (I.W p).card := by
    rw [hV, length_virtualSenders]
    have := hchunk g hg
    omega
  set μ₀ := reqOf I.toLadderConfig (a * attemptLength k) S₀ with hμ₀
  -- round 1: the request
  have ho0 : roundOffset k (a * attemptLength k) = 1 := by
    simpa using roundOffset_attempt (k := k) a 0 (by omega)
  have hE0 : ¬ ladderE k ≤ a * attemptLength k := by simpa using hE 0 (by omega)
  have hR0 : (gS I adv (a * attemptLength k) I.q).receiver = S₀ := rfl
  have hT1 : (gS I adv (a * attemptLength k + 1) p).sender =
      ⟨I.W p, false, some μ₀, carriedRequests (inboxAt I adv (a * attemptLength k) p),
        fun _ => [], none⟩ := by
    rw [senderState_succ_eq]
    have hPlen : S₀.P.length ≤ 2 ^ k := by
      have := hPnd.length_le_card; simpa using this
    rw [s_o1 _ _ _ _ _ hE0 hret ho0 μ₀ ?hall ?hex ⟨rfl, rfl, rfl, rfl⟩ ?hchk, sender_W]
    case hall =>
      intro e he he1 μ pos hm
      have := inbox_src I adv _ p e he (he1 ▸ not_corruptAt_of_correct' hq _)
      rw [he1, hm] at this
      rcases List.mem_append.mp this with hr | hs
      · obtain ⟨-, -, hc⟩ := recvSend_cases _ _ _ _ _ hr
        rcases hc with ⟨-, -, hm'⟩ | ⟨-, -, -, hm'⟩ | ⟨-, -, -, -, hrest⟩
        · simp only [LadderMsg.request.injEq] at hm'
          exact hm'.1
        · cases hm'
        · obtain ⟨_, _, _, _, _, _, hm'⟩ := hrest; cases hm'
      · obtain ⟨-, -, μ'', -, hc⟩ := sendSend_cases _ _ _ _ _ _ hs
        rcases hc with ⟨-, hm'⟩ | ⟨-, -, -, -, -, hrest⟩ | ⟨-, -, hrest⟩
        · cases hm'
        · obtain ⟨_, _, hm'⟩ := hrest; cases hm'
        · obtain ⟨_, _, hm'⟩ := hrest; cases hm'
    case hex =>
      refine ⟨S₀.P.idxOf p, ?_, List.idxOf_lt_length_of_mem hpP, List.getElem?_idxOf hpP⟩
      apply inbox_of_send I adv _ I.q p _ (not_corruptAt_of_correct' hq _)
      apply List.mem_append_left
      exact recvSend_request _ _ _ hE0 hd ho0 p hpP
    case hchk =>
      simp only [hμ₀, reqOf, not_or, not_lt]
      refine ⟨hPlen, hd1, ?_, hload⟩
      exact le_min hds (by omega)
  -- the invariant through the Bisect rounds
  have hinv : ∀ j, 1 ≤ j → j ≤ 2 * k + 1 → SInv I adv p a g j := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj
      by_cases hj0 : j = 0
      · subst hj0
        dsimp only [SInv]
        rw [hT1]
        refine ⟨rfl, rfl, rfl, rfl, fun e _ => ?_, fun i hi => by omega⟩
        simp [iterB_zero, initialReceiver]
      · exact inv_step I adv p a g hq hpc hsched hunf hd hb hgP hg hpg hW0 j (by omega) (by omega)
          (ih (by omega) (by omega))
  have hSk := hinv (2 * k + 1) (by omega) le_rfl
  have hSk' := hSk
  dsimp only [SInv] at hSk'
  obtain ⟨hret1, hμ1, hpend1, hheard1, -, hhon1⟩ := hSk'
  -- Bisect validity at the leaves
  have hval : ∀ e < S₀.d, (p, e) ∉ (iterB S₀.A V (amsgs I adv a) k).F ∧
      (iterB S₀.A V (amsgs I adv a) k).weight (p, e) ≤
        ((interval ((iterB S₀.A V (amsgs I adv a) k).node (p, e))) ∩ I.W p).card :=
    fun e he => iterB_valid k S₀.A V hVnd (amsgs I adv a) (p, e)
      ((mem_virtualSenders g S₀.d (p, e)).mpr ⟨hpg, he⟩) (I.W p) hW0 k le_rfl
      (fun i hi => hhon1 i (by omega) e he)
  set U := aU I adv a k with hU
  set Φ := finishBisect U with hΦ
  have hUb : U.bisect = U.groups.map (fun g' => iterB S₀.A (virtualSenders g' S₀.d)
      (amsgs I adv a) k) := rfl
  have hleaf : ∀ e < S₀.d, ∃ v, groupLeaf U (p, e) = some v ∧ v ∈ I.W p ∧
      leafOutput V (iterB S₀.A V (amsgs I adv a) k) (p, e) = some v := by
    intro e he
    obtain ⟨v, hv, hvW⟩ := iterB_leaf_mem k S₀.A V hVnd (amsgs I adv a) (p, e)
      ((mem_virtualSenders g S₀.d (p, e)).mpr ⟨hpg, he⟩) (I.W p) (hval e he).1 (hval e he).2
    refine ⟨v, ?_, hvW, hv⟩
    rw [groupLeaf_eq U _ hUb hgP g hg (p, e) hpg]
    show (leafOutput V (iterB S₀.A V (amsgs I adv a) k) (p, e) : Option (Fin (2 ^ k))).filter _ = _
    rw [hv]
    simp
  have hUP : U.P = S₀.P := rfl
  have hUF : U.F = S₀.F := rfl
  have hUd : U.d = S₀.d := rfl
  have hpΦF : p ∉ Φ.F := by
    rw [hΦ]
    unfold finishBisect
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or, not_and,
      not_exists]
    refine ⟨by rw [hUF]; exact hpF, fun _ e he hnone => ?_⟩
    rw [hUd] at he
    obtain ⟨v, hv, -⟩ := hleaf e he
    rw [hv] at hnone; simp at hnone
  have hpΦP : p ∈ Φ.P := (finishBisect_spec U p (by rw [hUP]; exact hpP) hpΦF).1
  have hqsub : Φ.query p ⊆ I.W p := by
    intro w hw
    rw [hΦ, finishBisect_query, Finset.mem_biUnion] at hw
    obtain ⟨e, he, hw⟩ := hw
    rw [hUd, Finset.mem_range] at he
    obtain ⟨v, hv, hvW, -⟩ := hleaf e he
    rw [hv, Option.mem_toFinset, Option.mem_def, Option.some_inj] at hw
    rw [← hw]; exact hvW
  have hk0 : 1 ≤ k ∨ (V.length ≤ 1 ∧ S₀.A = ∅) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · right
      have h2k : 2 ^ k = 1 := by rw [hk0]; rfl
      have hM1 : I.M ≤ 1 := by omega
      have hgl : g.length ≤ 1 := by
        have := hgnd.length_le_card
        simp only [Fintype.card_fin] at this
        omega
      have hdl : S₀.d ≤ 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [hV, length_virtualSenders]; nlinarith
      · rw [← Finset.card_eq_zero]; omega
    · exact Or.inl hk0
  have hqcard : (Φ.query p).card = S₀.d := by
    rw [hΦ, finishBisect_query, Finset.card_biUnion]
    · rw [hUd]
      have : ∀ e ∈ Finset.range S₀.d, ((groupLeaf U (p, e)).toFinset).card = 1 := by
        intro e he
        obtain ⟨v, hv, -⟩ := hleaf e (Finset.mem_range.mp he)
        rw [hv]; simp
      rw [Finset.sum_congr rfl this]; simp
    · intro e he e' he' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      rw [hUd, Finset.mem_coe, Finset.mem_range] at he he'
      obtain ⟨v, hv, -, hl⟩ := hleaf e he
      obtain ⟨v', hv', -, hl'⟩ := hleaf e' he'
      rw [hv, Option.mem_toFinset, Option.mem_def, Option.some_inj] at h1
      rw [hv', Option.mem_toFinset, Option.mem_def, Option.some_inj] at h2
      rw [h1] at hl; rw [h2] at hl'
      have := (group_leaf_facts S₀.A V (amsgs I adv a) hVnd hk0 (p, e) (p, e') w hl hl').1
      exact hne (congrArg Prod.snd this)
  obtain ⟨hmid1, hmid2, hmid3⟩ := attempt_mid I adv a hsched hd hb
  -- the query round `2k + 2`
  have hoq : roundOffset k (a * attemptLength k + (2 * k + 1)) = 2 * k + 2 :=
    roundOffset_attempt a _ (by omega)
  have hRq : (gS I adv (a * attemptLength k + (2 * k + 1)) I.q).receiver = Φ := hmid1
  have hΦd : Φ.done = false := by rw [hΦ, finishBisect_done]; simpa [hU, aU] using hd
  have hT2 : (gS I adv (a * attemptLength k + (2 * k + 2)) p).sender =
      { (gS I adv (a * attemptLength k + (2 * k + 1)) p).sender with pending := some (Φ.query p) } := by
    rw [show a * attemptLength k + (2 * k + 2) = a * attemptLength k + (2 * k + 1) + 1 by ring,
      senderState_succ_eq]
    apply s_query _ _ _ _ _ (hE _ (by omega)) hret1 hoq
      (hgood_at I adv p a hq hunf (2 * k + 1) (by omega) _ hheard1 hμ1)
    · intro e he he1 L hm
      have := inbox_src I adv _ p e he (he1 ▸ not_corruptAt_of_correct' hq _)
      rw [he1, hm] at this
      rcases List.mem_append.mp this with hr | hs
      · rw [hRq] at hr
        obtain ⟨-, -, hc⟩ := recvSend_cases _ _ _ _ _ hr
        rcases hc with ⟨-, -, hm'⟩ | ⟨-, -, -, hm'⟩ | ⟨-, ho2, -⟩
        · cases hm'
        · simp only [LadderMsg.query.injEq] at hm'; exact hm'
        · exact absurd hoq ho2
      · obtain ⟨-, -, μ'', -, hc⟩ := sendSend_cases _ _ _ _ _ _ hs
        rcases hc with ⟨-, hm'⟩ | ⟨-, -, -, -, -, hrest⟩ | ⟨-, -, hrest⟩
        · cases hm'
        · obtain ⟨_, _, hm'⟩ := hrest; cases hm'
        · obtain ⟨_, _, hm'⟩ := hrest; cases hm'
    · apply inbox_of_send I adv _ I.q p _ (not_corruptAt_of_correct' hq _)
      apply List.mem_append_left
      rw [hRq]
      exact recvSend_query _ _ _ (hE _ (by omega)) hΦd hoq p hpΦP
    · rw [hμ1, hqcard]; rfl
    · rw [sender_W]; exact hqsub
  -- the data round `2k + 3`
  have hod : roundOffset k (a * attemptLength k + (2 * k + 2)) = 2 * k + 3 :=
    roundOffset_attempt a _ (by omega)
  have hT2ret : (gS I adv (a * attemptLength k + (2 * k + 2)) p).sender.returned = false := by
    rw [hT2]; exact hret1
  have hT2μ : (gS I adv (a * attemptLength k + (2 * k + 2)) p).sender.μ = some μ₀ := by
    rw [hT2]; exact hμ1
  have hT2heard : (gS I adv (a * attemptLength k + (2 * k + 2)) p).sender.heard =
      carriedRequests (inboxAt I adv (a * attemptLength k) p) := by
    rw [hT2]; exact hheard1
  have hT2pend : (gS I adv (a * attemptLength k + (2 * k + 2)) p).sender.pending =
      some (Φ.query p) := by rw [hT2]
  have e1 : (a + 1) * attemptLength k = a * attemptLength k + (2 * k + 2) + 1 := by
    rw [Nat.succ_mul, hL]; ring
  constructor
  · rw [hmid3, startAttempt_F]
    apply collectData_keep Φ _ p hpΦF
    apply inbox_of_send I adv _ p I.q _ (not_corruptAt_of_correct' hpc _)
    apply List.mem_append_right
    exact sendSend_data _ _ _ _ (hE _ (by omega)) hT2ret μ₀ hT2μ hod _ hT2pend
  · rw [e1, senderState_succ_eq,
      s_other _ _ _ _ _ (hE _ (by omega)) hT2ret (by omega) (by omega) (by omega)
        (hgood_at I adv p a hq hunf (2 * k + 2) (by omega) _ hT2heard hT2μ)]
    exact hT2ret

end AttemptOK

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Final
variable {n k : ℕ}

/-- One receiver step keeps `P` a sublist of the previous one. -/
def PSub (S S' : LadderReceiver n k) : Prop := S'.P.Sublist S.P

lemma psub_ite {c : Prop} {_ : Decidable c} {S A B : LadderReceiver n k}
    (ha : PSub S A) (hb : PSub S B) : PSub S (if c then A else B) := by
  split <;> assumption

lemma psub_trans {S S' S'' : LadderReceiver n k} (h1 : PSub S S') (h2 : PSub S' S'') :
    PSub S S'' := List.Sublist.trans h2 h1

lemma psub_recv (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) : PSub S (ladderReceiverRecv cfg r S inbox) := by
  have hst : ∀ M s (X : LadderReceiver n k), PSub X (startAttempt M s X) := by
    intro M s X; unfold startAttempt PSub; split_ifs <;> exact List.Sublist.refl _
  have hmg : ∀ h (X : LadderReceiver n k), PSub X (moveGroups h X inbox) := by
    intro h X; unfold moveGroups PSub; exact List.Sublist.refl _
  have hfb : ∀ X : LadderReceiver n k, PSub X (finishBisect X) := by
    intro X; unfold finishBisect PSub; exact List.filter_sublist
  have hcd : ∀ X : LadderReceiver n k, PSub X (collectData X inbox) := by
    intro X; unfold collectData PSub; exact List.filter_sublist
  have hrefl : ∀ X : LadderReceiver n k, PSub X X := fun X => List.Sublist.refl _
  unfold ladderReceiverRecv
  have h1 : ∀ (c : Prop) (_ : Decidable c) (h : ℕ),
      PSub S (if c then moveGroups h S inbox else S) := fun c _ h =>
    psub_ite (hmg _ _) (hrefl _)
  have h2 : ∀ (S₁ : LadderReceiver n k), PSub S S₁ → ∀ (c : Prop) (_ : Decidable c),
      PSub S (if c then finishBisect S₁ else S₁) := fun S₁ hS c _ =>
    psub_ite (psub_trans hS (hfb _)) hS
  apply psub_ite (hrefl _)
  apply psub_ite
  · exact psub_trans (psub_trans (h2 _ (h1 _ _ _) _ _) (hcd _)) (hst _ _ _)
  · exact h2 _ (h1 _ _ _) _ _

lemma plen_rounds (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∀ i, (ladderRecvState I adv (r + i)).P.length ≤ (ladderRecvState I adv r).P.length
  | 0 => le_rfl
  | i + 1 => by
    rw [← Nat.add_assoc, recvState_succ_eq]
    exact (psub_recv _ _ _ _).length_le.trans (plen_rounds I adv r i)

lemma done_mono (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r i : ℕ)
    (hd : (ladderRecvState I adv r).done = true) : (ladderRecvState I adv (r + i)).done = true := by
  rw [attempt_frozen I adv r hd i]; exact hd

lemma after_E (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) :
    ∀ i, ladderRecvState I adv (ladderE k + i) = ladderRecvState I adv (ladderE k)
  | 0 => rfl
  | i + 1 => by
    rw [← Nat.add_assoc, recvState_succ_eq, after_E I adv i]
    unfold ladderReceiverRecv
    rw [if_pos (Or.inl (by omega))]

end Final

end EfronBroadcast.Main


open EfronBroadcast.Main in
theorem solution (k t : ℕ) (ht : t < 2 ^ k) (κ : ℕ) (I : LadderInstance (2 ^ k) k)
    (hG : ComparisonFamily κ k I.G) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (hadv : I.Admissible adv t) (hv : I.Valid adv.corruptions)
    (hq : IsCorrect adv.corruptions I.q) (r : ℕ) (p : Party (2 ^ k)) (hp : p ∈ I.P)
    (hpc : IsCorrect adv.corruptions p) :
    p ∉ (ladderRecvState I adv r).F := by
  have hP : I.P.Nodup := (hv.2.2.2 hq).1
  have hserve : I.serves p = true := (hv.2.2.2 hq).2 p hp hpc
  have hWp : I.M ≤ (I.W p).card := (hv.2.2.1 p hpc hserve).1
  have hM : I.M ≤ 2 ^ k := hv.1
  have hunf := hadv.2
  have hR : 0 < attemptsPerScale k := by unfold attemptsPerScale; omega
  have hEeq : ladderE k = (k + 1) * attemptsPerScale k * attemptLength k := rfl
  -- the load bound at the start of each scale, from Claim 13
  have hscale : ∀ s ≤ k,
      (ladderRecvState I adv (s * attemptsPerScale k * attemptLength k)).done = false →
      2 ^ s * (ladderRecvState I adv (s * attemptsPerScale k * attemptLength k)).P.length ≤
        2 * 2 ^ k := by
    intro s
    induction s with
    | zero =>
      intro _ _
      have h0 : (ladderRecvState I adv (0 * attemptsPerScale k * attemptLength k)).P = I.P := by
        rw [Nat.zero_mul, Nat.zero_mul, ladderRecvState_zero]
        unfold startAttempt; split_ifs <;> rfl
      rw [h0]
      have := hP.length_le_card
      simp only [Fintype.card_fin] at this
      omega
    | succ s ih =>
      intro hs hd'
      have hd : (ladderRecvState I adv (s * attemptsPerScale k * attemptLength k)).done = false := by
        by_contra h
        have := done_mono I adv (s * attemptsPerScale k * attemptLength k)
          (attemptsPerScale k * attemptLength k) (by simpa using h)
        rw [show s * attemptsPerScale k * attemptLength k + attemptsPerScale k * attemptLength k =
          (s + 1) * attemptsPerScale k * attemptLength k by ring] at this
        rw [this] at hd'; simp at hd'
      have hih := ih (by omega) hd
      have hc13 := scale_progress k t ht κ I hG adv hadv hv hq s (by omega)
      simp only at hc13
      have hle : (s + 1) * attemptsPerScale k * attemptLength k ≤ ladderE k := by
        rw [hEeq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hAlt := ((bnd_all I adv hP ((s + 1) * attemptsPerScale k) hle).2.2 hd').2.2.1
      have hpos : (0 : ℤ) < (I.M : ℤ) -
          ((ladderRecvState I adv ((s + 1) * attemptsPerScale k * attemptLength k)).A.card : ℤ) := by
        have : ((ladderRecvState I adv ((s + 1) * attemptsPerScale k * attemptLength k)).A.card : ℤ)
            < I.M := by exact_mod_cast hAlt
        linarith
      set P₀ := (ladderRecvState I adv (s * attemptsPerScale k * attemptLength k)).P.length
      set P₁ := (ladderRecvState I adv ((s + 1) * attemptsPerScale k * attemptLength k)).P.length
      rcases hc13 hpos with h1 | h2
      · have : 2 ^ s * (4 * P₁) ≤ 2 ^ s * P₀ := Nat.mul_le_mul_left _ h1
        rw [pow_succ]
        nlinarith
      · have hA0 : ((ladderRecvState I adv (s * attemptsPerScale k * attemptLength k)).A.card : ℤ) ≥ 0 :=
          by positivity
        have hMk : (I.M : ℤ) ≤ 2 ^ k := by exact_mod_cast hM
        have hX : ((2 ^ s * P₁ : ℕ) : ℤ) = 2 ^ s * (P₁ : ℤ) := by push_cast; ring
        have hlt : ((2 ^ s * P₁ : ℕ) : ℤ) < 2 ^ k := by rw [hX]; linarith
        have hlt' : 2 ^ s * P₁ < 2 ^ k := by exact_mod_cast hlt
        rw [pow_succ]
        nlinarith
  -- the load bound at every attempt
  have hload : ∀ a, a < (k + 1) * attemptsPerScale k →
      (ladderRecvState I adv (a * attemptLength k)).done = false →
      2 ^ roundScale k (a * attemptLength k) *
        (ladderRecvState I adv (a * attemptLength k)).P.length ≤ 2 * 2 ^ k := by
    intro a ha hd
    rw [roundScale_boundary]
    have hs : a / attemptsPerScale k ≤ k :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hR).mpr ha)
    have hsa : a / attemptsPerScale k * attemptsPerScale k * attemptLength k ≤ a * attemptLength k :=
      Nat.mul_le_mul_right _ (Nat.div_mul_le_self a _)
    obtain ⟨i, hi⟩ : ∃ i, a * attemptLength k =
        a / attemptsPerScale k * attemptsPerScale k * attemptLength k + i :=
      ⟨_, (Nat.add_sub_cancel' hsa).symm⟩
    have hds : (ladderRecvState I adv
        (a / attemptsPerScale k * attemptsPerScale k * attemptLength k)).done = false := by
      by_contra h
      have := done_mono I adv _ i (by simpa using h)
      rw [← hi] at this; rw [this] at hd; simp at hd
    have hb := hscale _ hs hds
    have hl := plen_rounds I adv (a / attemptsPerScale k * attemptsPerScale k * attemptLength k) i
    rw [← hi] at hl
    exact (Nat.mul_le_mul_left _ hl).trans hb
  -- induction over attempts
  have hmain : ∀ a ≤ (k + 1) * attemptsPerScale k,
      p ∉ (ladderRecvState I adv (a * attemptLength k)).F ∧
      ((ladderRecvState I adv (a * attemptLength k)).done = false →
        (gS I adv (a * attemptLength k) p).sender.returned = false) := by
    intro a
    induction a with
    | zero =>
      intro _
      refine ⟨?_, fun _ => ?_⟩
      · rw [Nat.zero_mul, ladderRecvState_zero, startAttempt_F]; simp
      · rw [Nat.zero_mul]
        simp [gS, globalState, ladderMachine, ladderLocalInit, hserve]
    | succ a ih =>
      intro ha
      obtain ⟨hF, hret⟩ := ih (by omega)
      have hsched : (a + 1) * attemptLength k ≤ ladderE k := by
        rw [hEeq]; exact Nat.mul_le_mul_right _ ha
      by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
      · have hfz := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
        rw [Nat.succ_mul, hfz]
        exact ⟨hF, fun h => by rw [hd] at h; simp at h⟩
      · have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
        have hpP : p ∈ (ladderRecvState I adv (a * attemptLength k)).P :=
          (cover_rounds I adv (a * attemptLength k) p hp).resolve_right hF
        have := attempt_ok I adv hq hunf hP hM p hpc hWp a hsched hd' hF hpP (hret hd')
          (hload a (by omega) hd')
        exact ⟨this.1, fun _ => this.2⟩
  by_cases hr : r ≤ ladderE k
  · intro hpr
    have hm := (hmain ((k + 1) * attemptsPerScale k) le_rfl).1
    have := (stepMono_rounds I adv r (ladderE k - r)).2.1 hpr
    rw [Nat.add_sub_cancel' hr, hEeq] at this
    exact hm this
  · obtain ⟨i, rfl⟩ : ∃ i, r = ladderE k + i := ⟨r - ladderE k, by omega⟩
    rw [after_E, hEeq]
    exact (hmain _ le_rfl).1
