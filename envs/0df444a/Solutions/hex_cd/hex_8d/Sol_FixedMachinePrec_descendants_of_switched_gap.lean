-- Prove2me | solution 1 for FixedMachinePrec.descendants_of_switched_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:55:23.375249+00:00
-- url     : https://prove2.me/submissions/34ff2c05-2493-4389-976e-806aca072f70
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator



import Theorems.hex_8c.hex_06.Thm_FixedMachinePrec_switched_descendants_from_prefix_history

open FixedMachinePrec



private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]

private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩

private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩




set_option maxHeartbeats 1400000 in
theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (S₀ : List (Finset (Fin N))) (h₀ : IsFullSchedule prec m Finset.univ S₀)
    (walk : ∀ (p : Fin N → Fin N → Prop) [DecidableRel p], IsStrictOrder' p → ∀ U pri S,
    IsPriorityList p U pri → IsNormalized p m U pri S → ∀ k s, k < U.card → ∀ ext : Finset (Fin N),
    (∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) →
    let sep := fun L r => if r=0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e))  (several : 3 ≤ S₀.length)
    (normalized : List (Finset (Fin N))) (left right : List (Fin N)) (center : ℕ) :
    let seed := slotsBetween S₀ 0 S₀.length
    let finalSlot := S₀.getD (S₀.length-1) ∅
    let I := seed ∩ predCone prec finalSlot
    let flip := fun x y => prec y x
    let switched := Finset.univ \ weakPredCone flip finalSlot
    (seed = Finset.univ \ finalSlot) → (seed \ succCone flip finalSlot ⊆ switched) →
    (∀ x ∈ switched, localTime S₀ x < S₀.length) →
    IsPriorityList prec seed (left++right) → left.toFinset = I → right.toFinset = seed \ I →
    left.Pairwise (fun x y => rank x < rank y) → right.Pairwise (fun x y => rank x < rank y) →
    IsNormalized prec m seed (left++right) normalized → IsFullSchedule prec m Finset.univ (normalized++[finalSlot]) →
    Separates prec normalized I center → Separates flip normalized.reverse (seed \ I) (normalized.length+1-center) →
    let F := family prec rank m
    let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
    let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
      Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
    let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
    let atom := layer 1
    let node := fun V : Finset (Fin N) => ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
          a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
          ∃ Q, grouped (m+4) 2 Q ∧ ∃ P ∈ atom, ∃ B ∈ atom,
            (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
            (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
          ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
            (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
            (∀ x ∈ Z, q ≤ τ x) ∧
            ((∃ H, grouped 2 1 H ∧ (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
              (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
             ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
              (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
              (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))
    let cut := fun (W : Finset (Fin N)) (S : List (Finset (Fin N))) (t : ℕ) => ∃ (τ : Fin N → ℕ) (q : ℕ),
          ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
           (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
          ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
          (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
          (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
          ((∃ H, (∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H = P \ carry) ∧ (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                   (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
           ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
             (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
             (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))
    let E := unionSlots (normalized.drop center)
    let K := E ∩ (seed \ I)
    let rr := fun x => N+1-rank x
    ∀ (U : List (Finset (Fin N))) (marks : List ℕ) (last : ℕ),
      (∃ A B, A.toFinset=K ∧ B.toFinset=E \ K ∧ A.Pairwise (fun x y => rr x < rr y) ∧ B.Pairwise (fun x y => rr x < rr y) ∧ IsPriorityList flip E (A++B) ∧ IsNormalized flip m E (A++B) U) → IsFullSchedule flip m E U → U.length = (normalized.drop center).length →
      IsFullSchedule prec m seed (normalized.take center ++ U.reverse) →
      slotsBetween (normalized.take center ++ U.reverse) 0 center = slotsBetween normalized 0 center →
      let sep' := fun L t => if t=0 then L=∅ else Separates flip U L t
      (0::marks).Pairwise (· < ·) → (0::marks).getLast? = some last → sep' K last →
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ U.length ∧ ∃ k ≤ N, Separates flip U (K.filter fun x => rr x ≤ k) t) →
      (0::marks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        sep' L a ∧ sep' L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      let S := normalized.take center ++ U.reverse
      let actual := center :: (marks.reverse.map (fun q => normalized.length+1-q))
      ∀ A ∈ gaps S actual, A ≠ slotsBetween normalized 0 center → m < A.card →
      ∀ p q k : ℕ, p < q → q ≤ U.length+1 → k ≤ N →
      (q=U.length+1 → k=N) →
      let L := K.filter (fun x => rr x ≤ k)
      sep' L p → (q < U.length+1 → Separates flip U L q) →
      (q < U.length+1 → ∃ e ∈ U.getD (q-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      A = slotsBetween U p q → IsFullSchedule flip m A ((U.drop p).take (q-1-p)) →
      let G := Finset.univ \ weakPredCone flip finalSlot
      let firstEntry := G ∩ Atom.rankSuffixSet rr (k+1)
      let companion := succCone flip finalSlot
      (A ∩ (firstEntry ∪ companion) = A \ L) →
      (∀ x ∈ firstEntry ∪ companion, x ∈ seed) →
      (p ≠ 0 → ∀ x ∈ firstEntry ∪ companion, x ∈ E → localTime U x ≤ p → x ∈ weakPredCone flip (U.getD (p-1) ∅)) →
      ∃ D : Finset (Finset (Fin N)), A ∈ D ∧ (∀ X ∈ D, X ≠ A → node X) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G) := by
  classical
  let seed := slotsBetween S₀ 0 S₀.length
  let finalSlot := S₀.getD (S₀.length-1) ∅
  let I := seed ∩ predCone prec finalSlot
  dsimp only
  intro cover hsw hpast pri leftEq rightEq lr rR norm complete sep dual
  change seed = Finset.univ \ finalSlot at cover
  change IsFullSchedule prec m Finset.univ (normalized ++ [finalSlot]) at complete
  have finalMem : finalSlot ∈ normalized++[finalSlot] := by simp
  have last {x} (hx : x∈finalSlot) : x∈(normalized++[finalSlot])[normalized.length]'(by simp) := by simpa using hx
  have emptySucc : succCone prec finalSlot = ∅ := by
    ext x; simp only [succCone,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨b,hb,hbx⟩
    have hu : unionSlots (normalized++[finalSlot]) = Finset.univ := complete.2.2.1
    obtain ⟨i,hi,xi⟩ := location (s := normalized++[finalSlot]) (x := x) (by rw [hu];simp)
    have lt := complete.2.2.2 _ _ (show normalized.length < (normalized++[finalSlot]).length by simp) hi _ _ (last hb) xi hbx
    simp only [List.length_append,List.length_singleton] at hi;omega
  have spec : seed = predCone prec finalSlot ∪ (Finset.univ \ weakSuccCone prec finalSlot) := by
    have sub : predCone prec finalSlot ⊆ seed := by
      intro x hp;obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hp).2
      rw [cover];exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun xz => (complete.1 _ finalMem).2 x xz z hz hxz⟩
    rw [weakSuccCone,emptySucc,Finset.empty_union,← cover,Finset.union_eq_right.mpr sub]
  exact switched_descendants_from_prefix_history m prec hm hp rank hr seed finalSlot [] Finset.univ (Or.inl rfl) spec normalized center norm.1 complete sep dual
