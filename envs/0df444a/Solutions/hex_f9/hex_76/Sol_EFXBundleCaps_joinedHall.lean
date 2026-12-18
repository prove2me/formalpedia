-- Prove2me | solution 1 for EFXBundleCaps.joinedHall
-- status  : ACCEPTED   (prove)
-- author  : @Mahmoud Fakhry
-- created : 2026-12-17T00:55:48.851508+00:00
-- url     : https://prove2.me/submissions/68e8c0f9-e121-4310-9772-7308acef5073

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Hall.Finite

/-!
# Bundle caps and Hall matching for strong EFX

The main result is EFX.deepHall below. The proof is finite and assumes only the
standard Lean axioms. Agents in I have arbitrary monotone valuations, and agents
in J satisfy the stated comparison rule relative to their own exception sets.
-/

/-! ## Allocations, deletions and local changes -/
open Finset
namespace EFX
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
def Fair (v : I → Finset G → ℝ) (A : I → Finset G) : Prop :=
  ∀ i j, ∀ g ∈ A j, v i ((A j).erase g) ≤ v i (A i)
def Sep (A : I → Finset G) : Prop := ∀ i j, i ≠ j → Disjoint (A i) (A j)
def pool (A : I → Finset G) : Finset G := univ \ univ.biUnion A
theorem count (A : I → Finset G) (ha : Sep A) :
    (pool A).card + (∑ i, (A i).card) = Fintype.card G := by
  have h : (univ.biUnion A).card = ∑ i, (A i).card :=
    card_biUnion (fun i _ j _ hn => ha i j hn)
  rw [← h, pool, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
def OK (v : I → Finset G → ℝ) (D : I → Finset G) (X : Finset G) :=
  ∀ i, ∀ g ∈ X, v i (X.erase g) ≤ v i (D i)
theorem pool_dis (A : I → Finset G) (i : I) : Disjoint (pool A) (A i) := by
  rw [disjoint_left]
  exact fun _ h hi => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)

omit [Fintype G] [DecidableEq G] in
theorem permcard (A : I → Finset G) (f : I → I) (hf : Function.Injective f) :
    ∑ i, (A (f i)).card = ∑ i, (A i).card :=
  sum_bijective f (Finite.injective_iff_bijective.mp hf) (by simp) (by simp)

omit [Fintype G] in
theorem smallest (v : I → Finset G → ℝ) (hm : ∀ i, Monotone (v i))
    (A : I → Finset G) (X : Finset G) (hw : ∃ i, v i (A i) < v i X) :
    ∃ Z ⊆ X, 1 ≤ Z.card ∧ (∃ i, v i (A i) < v i Z) ∧
      (∀ i, ∀ g ∈ Z, v i (Z.erase g) ≤ v i (A i)) := by
  classical
  let S := X.powerset.filter (fun Z => ∃ i, v i (A i) < v i Z)
  obtain ⟨Z,hZ,hmin⟩ := S.exists_min_image card ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hw⟩⟩
  obtain ⟨hsub,hpref⟩ := mem_filter.mp hZ
  have hx := mem_powerset.mp hsub
  refine ⟨Z,hx,?_,hpref,?_⟩
  · obtain ⟨i,h⟩ := hpref
    apply card_pos.mpr
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0] at h
    exact not_le.mpr h (hm i (empty_subset _))
  · intro i g hg
    by_contra! h
    exact not_le.mpr (card_lt_card (erase_ssubset hg)) (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hx), i, h⟩))
end EFX
open Finset Relation
namespace EFX
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
theorem appendPrecise [DecidableEq I] {v : I → Finset G → ℝ} {A : I → Finset G} (hm : ∀ i, Monotone (v i)) (sep : Sep A) (fair : Fair v A)
    (u : I) (g : G) (hg : g ∈ pool A)
    (safe : ∀ i, ∀ x ∈ insert g (A u), v i ((insert g (A u)).erase x) ≤ v i (A i)) :
    ∃ B, Sep B ∧ Fair v B ∧ (∀ i, v i (A i) ≤ v i (B i)) ∧
    (∀ i, B i = if i = u then insert g (A i) else A i) ∧ pool B = (pool A).erase g := by
  classical
  let B : I → Finset G := fun j => if j = u then insert g (A j) else A j
  have incl (i : I) : A i ⊆ B i := by unfold B; split <;> simp
  have gain (i : I) := hm i (incl i)
  have fresh (i : I) : g ∉ A i := disjoint_left.mp (pool_dis A i) hg
  refine ⟨B, ?_, ?_, gain, ?_, ?_⟩
  · intro i j ne
    by_cases e : i = u
    · subst i
      simp [B,Ne.symm ne,fresh,sep _ _ ne]
    by_cases d : j = u
    · subst j
      simp [B,e,fresh,sep _ _ ne]
    simpa [B,e,d] using sep i j ne
  · intro i j x hx
    apply le_trans _ (gain i)
    by_cases e : j = u
    · subst j
      simp only [B,if_pos rfl] at hx ⊢
      exact safe i x hx
    simp only [B,if_neg e] at hx ⊢
    exact fair i j x hx
  · exact fun _ => rfl
  · ext x
    simp only [pool,mem_sdiff,mem_univ,mem_biUnion,true_and,mem_erase,not_exists]
    constructor
    · intro h
      exact ⟨fun e => h u (by simp [B,e]), fun i hx => h i (incl i hx)⟩
    rintro ⟨hne,hn⟩ i
    by_cases e : i = u <;> simp [B,e,hne,hn]
end EFX

/-! ## Realizing a directed cycle by a permutation -/
namespace EFX

/- Reachable vertices admit a permutation closing a path to its start.
   Maintain witnesses for all discovered vertices, so a repeated vertex
   only reuses its witness. -/
namespace EFXPaths
variable {I : Type} (E : I → I → Prop)

private def Covered (s : I) (S : Set I) : Prop :=
  ∀ y ∈ S, ∃ f : I → I, Function.Injective f ∧ f y = s ∧
    (∀ i, i ≠ y → f i = i ∨ E i (f i)) ∧ (∀ i, i ∉ S → f i = i)

private theorem cover {s t : I} (ht : Relation.ReflTransGen E s t) :
    ∃ S : Set I, t ∈ S ∧ Covered E s S := by
  classical
  induction ht with
  | refl =>
    refine ⟨{s}, Set.mem_singleton _, ?_⟩
    intro y hy
    change y = s at hy
    exact ⟨id, Function.injective_id, hy, fun _ _ => Or.inl rfl, fun _ _ => rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨S, hy, hS⟩ := ih
    by_cases hz : z ∈ S
    · exact ⟨S, hz, hS⟩
    refine ⟨insert z S, Set.mem_insert _ _, ?_⟩
    intro w hw
    have outside : ∀ i, i ∉ insert z S → i ∉ S := by
      intro i hi hiS
      exact hi (Set.mem_insert_of_mem z hiS)
    rcases Set.mem_insert_iff.mp hw with rfl | hwS
    · obtain ⟨f, hf, fy, hmove, hfix⟩ := hS y hy
      refine ⟨f ∘ Equiv.swap y w, hf.comp (Equiv.swap y w).injective, ?_, ?_, ?_⟩
      · simpa using fy
      · intro i hi
        by_cases hiy : i = y
        · subst i
          right
          simpa [hfix w hz] using hyz
        · simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hiy hi] using hmove i hiy
      · intro i hi
        have hiy : i ≠ y := by rintro rfl; exact outside _ hi hy
        have hiw : i ≠ w := by rintro rfl; exact hi (Set.mem_insert _ _)
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hiy hiw,
          hfix i (outside i hi)]
    · obtain ⟨f, hf, fw, hmove, hfix⟩ := hS w hwS
      exact ⟨f, hf, fw, hmove, fun i hi => hfix i (outside i hi)⟩

theorem close {s t : I} (ht : Relation.ReflTransGen E s t) :
    ∃ f : I → I, Function.Injective f ∧ f t = s ∧ ∀ i, i ≠ t → f i = i ∨ E i (f i) := by
  obtain ⟨S, htS, hS⟩ := cover E ht
  obtain ⟨f, hf, ft, hmove, _⟩ := hS t htS
  exact ⟨f, hf, ft, hmove⟩

end EFXPaths
theorem cycle_exists {I : Type} (E : I → I → Prop)
    (h : ∃ i, Relation.TransGen E i i) :
    ∃ f : I → I, Function.Injective f ∧ (∀ i, f i = i ∨ E i (f i)) ∧ ∃ i, E i (f i) := by
  classical
  obtain ⟨s, hs⟩ := h
  have pred : ∃ t, Relation.ReflTransGen E s t ∧ E t s := by
    cases hs with
    | single e => exact ⟨s, .refl, e⟩
    | tail p e => exact ⟨_, p.to_reflTransGen, e⟩
  obtain ⟨t, p, e⟩ := pred
  obtain ⟨f, hf, ft, hmove⟩ := EFXPaths.close E p
  have et : E t (f t) := by rw [ft]; exact e
  refine ⟨f, hf, ?_, t, et⟩
  intro i
  by_cases hi : i = t
  · subst i; exact Or.inr et
  exact hmove i hi
theorem source_exists {I : Type} [Fintype I] (E : I → I → Prop)
    (h : ∀ i, ¬ Relation.TransGen E i i) (t : I) :
    ∃ s : I, (∀ i, ¬ E i s) ∧ Relation.ReflTransGen E s t := by
  classical
  let : Std.Irrefl (Relation.TransGen E) := ⟨h⟩
  let : IsTrans I (Relation.TransGen E) := ⟨fun _ _ _ a b => a.trans b⟩
  have hw := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen E)
  have source : ∀ y, ∃ s, (∀ i, ¬ E i s) ∧ Relation.ReflTransGen E s y := by
    intro y
    induction y using hw.induction with
    | h y ih =>
      by_cases hy : ∃ i, E i y
      · obtain ⟨i, hi⟩ := hy
        obtain ⟨s, hs, hsi⟩ := ih i (Relation.TransGen.single hi)
        exact ⟨s, hs, hsi.tail hi⟩
      · exact ⟨y, fun i hi => hy ⟨i,hi⟩, .refl⟩
  exact source t
end EFX

/-! ## Ordinary agents and a protected pool -/
open Finset
namespace EFX
variable {b r : ℕ}
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
variable {v : I → Finset G → ℝ} {A : I → Finset G}
def Capped (b r : ℕ) (v : I → Finset G → ℝ) (A : I → Finset G) : Prop :=
  Sep A ∧ Fair v A ∧ (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ b) ∧ r ≤ (pool A).card
def CapOptimal (b r : ℕ) (v : I → Finset G → ℝ) (A : I → Finset G) : Prop :=
  ∀ B, Capped b r v B → (∀ i, v i (A i) ≤ v i (B i)) →
    (∀ i, v i (B i) ≤ v i (A i)) ∧ (∑ i, (B i).card) ≤ ∑ i, (A i).card

private theorem maximalCap (hb : 1 ≤ b) (v : I → Finset G → ℝ) (hm : ∀ i, Monotone (v i))
    (hc : Fintype.card I + r ≤ Fintype.card G) :
    ∃ A, Capped b r v A ∧ ∀ B, Capped b r v B → (∀ i, v i (A i) ≤ v i (B i)) →
      (∀ i, v i (B i) ≤ v i (A i)) ∧ (∑ i, (B i).card) ≤ ∑ i, (A i).card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := G) (by omega)
  let S : I → Finset G := fun i => {e i}
  have hs : Sep S := by
    intro i j hij
    exact disjoint_singleton.mpr (fun h => hij (e.injective h))
  have hS : Capped b r v S := by
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro i j g hg
      have he : g = e j := mem_singleton.mp hg
      subst g
      apply hm i
      simp [S]
    · intro i
      simp [S,hb]
    · have hh := count S hs
      have he : (∑ i, (S i).card) = Fintype.card I := by simp [S]
      omega
  let candidates : Finset (I → Finset G) := univ.filter (Capped b r v)
  let score (X : I → Finset G) := ∑ i, v i (X i)
  have hn : candidates.Nonempty := ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  obtain ⟨C, hc', opt⟩ := exists_max_image candidates score hn
  let best := candidates.filter fun X => score X = score C
  have hb : best.Nonempty := ⟨C, mem_filter.mpr ⟨hc', rfl⟩⟩
  obtain ⟨A, ha, tie⟩ := exists_max_image best (fun X => ∑ i, (X i).card) hb
  obtain ⟨ha', eq⟩ := mem_filter.mp ha
  refine ⟨A, (mem_filter.mp ha').2, ?_⟩
  intro B good h
  have hB : B ∈ candidates := mem_filter.mpr ⟨mem_univ _, good⟩
  have hle : score B ≤ score A := eq.symm ▸ opt B hB
  constructor
  · intro i
    by_contra! hn'
    exact (not_lt.mpr hle) (sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, hn'⟩)
  · have hge : score A ≤ score B := sum_le_sum fun i _ => h i
    exact tie B (mem_filter.mpr ⟨hB, (le_antisymm hle hge).trans eq⟩)
private theorem noMoveCap (ha : Capped b r v A) (opt : CapOptimal b r v A) (t : I) (f : I → I)
    (hf : Function.Injective f)
    (hi : ∀ i, i ≠ t → f i = i ∨ v i (A i) < v i (A (f i)))
    (Z : Finset G) (sub : Z ⊆ A (f t) ∪ pool A)
    (lower : 1 ≤ Z.card) (upper : Z.card ≤ b)
    (room : Z.card + r ≤ (pool A).card + (A (f t)).card)
    (safe : ∀ i, ∀ g ∈ Z, v i (Z.erase g) ≤ v i (A i))
    (gain : v t (A t) ≤ v t Z)
    (strict : v t (A t) < v t Z ∨ (A (f t)).card < Z.card) : False := by
  classical
  let B := fun i => if i = t then Z else A (f i)
  have bt : B t = Z := by simp [B]
  have bn : ∀ i, i ≠ t → B i = A (f i) := fun i h => if_neg h
  have h : ∀ i, v i (A i) ≤ v i (B i) := by
    intro i
    by_cases he : i = t
    · subst i; rwa [bt]
    rw [bn i he]
    rcases hi i he with e|e
    · rw [e]
    · exact e.le
  have d : ∀ i, t ≠ i → Disjoint Z (A (f i)) := by
    intro i hn
    exact Disjoint.mono_left sub (disjoint_union_left.mpr ⟨ha.1 _ _ (hf.ne hn), pool_dis A _⟩)
  have sep : Sep B := by
    intro i j hn
    by_cases he : i = t
    · subst i; rw [bt, bn j (Ne.symm hn)]; exact d j hn
    rw [bn i he]
    by_cases he' : j = t
    · subst j; rw [bt]; exact (d i (Ne.symm hn)).symm
    rw [bn j he']
    exact ha.1 _ _ (hf.ne hn)
  have eq : (∑ i, (B i).card) + (A (f t)).card = (∑ i, (A i).card) + Z.card := by
    have e : ∑ i ∈ univ.erase t, (B i).card = ∑ i ∈ univ.erase t, (A (f i)).card :=
      sum_congr rfl (fun i hi => by rw [bn i (mem_erase.mp hi).1])
    have a := sum_erase_add univ (fun i => (B i).card) (mem_univ t)
    have b := sum_erase_add univ (fun i => (A (f i)).card) (mem_univ t)
    rw [bt, e] at a
    rw [permcard A f hf] at b
    omega
  have hb : Capped b r v B := by
    refine ⟨sep, ?_, ?_, ?_⟩
    · intro i j g hg
      apply le_trans _ (h i)
      by_cases he : j = t
      · subst j; rw [bt] at hg ⊢; exact safe i g hg
      rw [bn j he] at hg ⊢
      exact ha.2.1 i _ g hg
    · intro i
      by_cases he : i = t
      · subst i; rw [bt]; exact ⟨lower,upper⟩
      rw [bn i he]; exact ha.2.2.1 _
    · have ca := count A ha.1
      have cb := count B sep
      omega
  obtain ⟨w,z⟩ := opt B hb h
  rcases strict with s|s
  · have := w t
    rw [bt] at this
    exact not_le.mpr s this
  · omega

private theorem richCapCycle [Nonempty I] (ha : Capped b r v A) (opt : CapOptimal b r v A)
    (D : I → Finset G) (inc : ∀ j, A j ⊆ D j) (hd : Sep D)
    (w : ∀ j, ∃ t Z, Z ⊆ D j ∧ 1 ≤ Z.card ∧ Z.card ≤ (A j).card ∧
      (∀ i, ∀ g ∈ Z, v i (Z.erase g) ≤ v i (A i)) ∧ v t (A t) < v t Z) :
    False := by
  classical
  choose t Z sub pos le safe gain using w
  let E : I → I → Prop := fun i j => v i (A i) < v i (Z j)
  have loop : ∃ i, Relation.TransGen E i i := by
    by_contra! hn
    obtain ⟨j,hj,_⟩ := source_exists E hn (Classical.arbitrary I)
    exact hj (t j) (gain j)
  obtain ⟨f,hf,step,k,hk⟩ := cycle_exists E loop
  let B : I → Finset G := fun i => if E i (f i) then Z (f i) else A (f i)
  have h (i : I) : v i (A i) ≤ v i (B i) := by
    by_cases e : E i (f i)
    · rw [show B i = Z (f i) from if_pos e]
      exact le_of_lt e
    rw [show B i = A (f i) from if_neg e, (step i).resolve_right e]
  have lim (i : I) : B i ⊆ D (f i) := by
    unfold B
    split
    · exact sub _
    exact inc _
  have sep : Sep B := fun i j hn =>
    Disjoint.mono (lim i) (lim j) (hd _ _ (hf.ne hn))
  have size (i : I) : 1 ≤ (B i).card ∧ (B i).card ≤ (A (f i)).card := by
    unfold B
    split
    · exact ⟨pos _, le _⟩
    exact ⟨(ha.2.2.1 _).1, le_rfl⟩
  have hb : Capped b r v B := by
    refine ⟨sep, ?_, fun i => ⟨(size i).1, (size i).2.trans (ha.2.2.1 _).2⟩, ?_⟩
    · intro i j g hg
      apply le_trans _ (h i)
      by_cases e : E j (f j)
      · rw [show B j = Z (f j) from if_pos e] at hg ⊢
        exact safe _ i g hg
      rw [show B j = A (f j) from if_neg e] at hg ⊢
      exact ha.2.1 i _ g hg
    have total : (∑ i, (B i).card) ≤ ∑ i, (A (f i)).card :=
      sum_le_sum fun i _ => (size i).2
    rw [permcard A f hf] at total
    have := count A ha.1
    have := count B sep
    have := ha.2.2.2
    omega
  have lt : v k (A k) < v k (B k) := by
    rw [show B k = Z (f k) from if_pos hk]
    exact hk
  exact not_le.mpr lt ((opt B hb h).1 k)
/-- A variable cap permits a large number of goods when the number of
designated agents is large. The optional one-unit discount on the lower
bound is valid as soon as r ≥ b−2. -/
theorem prepareDeepCap [Nonempty I] (v : I → Finset G → ℝ) (hm : ∀ i, Monotone (v i))
    (hr : 0 < r) (hb : 3 ≤ b)
    (hl : b * Fintype.card I + (b-1)*r ≤ Fintype.card G + (if b ≤ r+2 then 1 else 0))
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*r + b) :
    ∃ A, Sep A ∧ Fair v A ∧ (b-1)*r ≤ (pool A).card ∧
    (∀ i, ((A i).card - 1)*r ≤ (pool A).card) ∧
    ∀ i, ∀ X ⊆ pool A, X.card*r < (pool A).card → v i X ≤ v i (A i) := by
  classical
  have rs : (b-1)*r + r = b*r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have rt : 2*r ≤ (b-1)*r := Nat.mul_le_mul_right r (by omega)
  rw [Nat.succ_mul] at hc
  have ki := Fintype.card_pos (α := I)
  have K : 3*Fintype.card I ≤ b * Fintype.card I := Nat.mul_le_mul_right _ hb
  have hkl : Fintype.card I + (b-1)*r ≤ Fintype.card G := by split at hl <;> omega
  obtain ⟨A,ha,opt⟩ := maximalCap (show 1 ≤ b by omega) v hm hkl
  have ct := count A ha.1
  have low := ha.2.2.2
  have budget (i : I) : (b-1)*r+b ≤ (pool A).card+(A i).card + (if b ≤ r+2 then 1 else 0) := by
    have upper : ∑ j ∈ univ.erase i, (A j).card ≤ ∑ _j ∈ univ.erase i, b :=
      sum_le_sum fun j _ => (ha.2.2.1 j).2
    have h := sum_erase_add univ (fun j => (A j).card) (mem_univ i)
    have h' := sum_erase_add univ (fun _j : I => b) (mem_univ i)
    simp only [sum_const,card_univ,smul_eq_mul] at h' upper
    rw [Nat.mul_comm (Fintype.card I) b] at h'
    omega
  have safe (i : I) (X : Finset G) (sub : X ⊆ pool A) (sz : X.card ≤ b)
      (hX : X.card*r < (pool A).card) : v i X ≤ v i (A i) := by
    apply le_of_not_gt; intro bad
    obtain ⟨Z,z,pos,⟨j,gain⟩,ok⟩ := smallest v hm A X ⟨i,bad⟩
    have bound := card_le_card z
    refine noMoveCap ha opt j id Function.injective_id (fun _ _ => Or.inl rfl)
      Z (z.trans (sub.trans subset_union_right)) pos (by omega) ?_ ok gain.le (Or.inl gain)
    simp only [id_eq]
    have ru := budget j
    have := (ha.2.2.1 j).1
    split at ru
    · by_cases eq : X.card = b
      · rw [eq] at hX
        omega
      omega
    omega
  by_cases done : (pool A).card ≤ b*r+r
  · refine ⟨A,ha.1,ha.2.1,by omega,?_,?_⟩
    · intro i
      exact (Nat.mul_le_mul_right r (Nat.sub_le_sub_right (ha.2.2.1 i).2 1)).trans low
    intro i X sub h
    apply safe i X sub _ h
    apply le_of_not_gt; intro bad
    have h' := Nat.mul_le_mul_right r (show b+1 ≤ X.card by omega)
    rw [Nat.succ_mul] at h'
    omega
  have kr : Fintype.card I ≤ (pool A).card := by
    have hb' := Nat.mul_le_mul_left b hr
    rw [Nat.mul_one] at hb'
    split at hl <;> omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := ↥(pool A))
    (by rw [Fintype.card_coe]; exact kr)
  let D := fun i => insert (f i).val (A i)
  have hd : Sep D := by
    intro i j ne
    exact disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim
      (fun e => ne (f.injective (Subtype.ext e))) (disjoint_left.mp (pool_dis A j) (f i).property),
      disjoint_insert_right.mpr ⟨disjoint_left.mp (pool_dis A i) (f j).property, ha.1 i j ne⟩⟩
  have inc (i) : A i ⊆ D i := subset_insert _ _
  apply Classical.byContradiction; intro nope
  apply richCapCycle ha opt D inc hd
  intro u
  have fresh : (f u).val ∉ A u := disjoint_left.mp (pool_dis A u) (f u).property
  have size : (D u).card = (A u).card + 1 := card_insert_of_notMem fresh
  by_cases grant : OK v A (D u)
  · have sz := (ha.2.2.1 u).2
    by_cases sm : (A u).card < b
    · exact (noMoveCap ha opt u id Function.injective_id (fun _ _ => Or.inl rfl)
        (D u) (insert_subset (mem_union_right _ (f u).property) subset_union_left)
        (by omega) (by omega) (by simp only [id_eq];omega) grant (hm u (inc u))
        (Or.inr (by simp only [id_eq];omega))).elim
    have ll : ∑ _j ∈ univ.erase u, 1 ≤ ∑ j ∈ univ.erase u, (A j).card :=
      sum_le_sum fun j _ => (ha.2.2.1 j).1
    have h := sum_erase_add univ (fun j => (A j).card) (mem_univ u)
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ u),card_univ] at ll
    obtain ⟨B,sep,fair,mon,eq,po⟩ := appendPrecise hm ha.1 ha.2.1 u _ (f u).property grant
    have ps : (pool B).card = b*r+r := by
      rw [po,card_erase_of_mem (f u).property]
      omega
    apply False.elim
    apply nope
    refine ⟨B,sep,fair,by omega,?_,?_⟩
    · intro i
      have c : (B i).card ≤ b+1 := by
        rw [eq i]
        split
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right (ha.2.2.1 i).2 1)
        exact le_trans (ha.2.2.1 i).2 (by omega)
      exact (Nat.mul_le_mul_right r (show (B i).card - 1 ≤ b by omega)).trans (by omega)
    intro i X sub lt
    rw [po] at sub
    refine (safe i X (sub.trans (erase_subset _ _)) ?_ (by omega)).trans (mon i)
    apply le_of_not_gt; intro bad
    have h' := Nat.mul_le_mul_right r (show b+1 ≤ X.card by omega)
    rw [Nat.succ_mul] at h'
    omega
  unfold OK at grant
  push Not at grant
  obtain ⟨i,x,hx,bad⟩ := grant
  obtain ⟨Z,z,pos,⟨j,gain⟩,ok⟩ := smallest v hm A _ ⟨i,bad⟩
  have lim := card_le_card z
  rw [card_erase_of_mem hx] at lim
  exact ⟨j,Z,z.trans (erase_subset _ _),pos,by omega,ok,gain⟩
end EFX

/-! ## Distributing the pool to designated agents -/
open Finset
namespace EFX

/-- Divide a pool into disjoint bundles within uniform cardinality bounds. -/
theorem split {J G : Type} [DecidableEq G] (S : Finset J) (P : Finset G) (lo hi : ℕ)
    (hl : lo*S.card ≤ P.card) (hu : P.card ≤ hi*S.card) :
    ∃ B : J → Finset G, S.biUnion B = P ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ j ∈ S, lo ≤ (B j).card ∧ (B j).card ≤ hi := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp only [card_empty, Nat.mul_zero, Nat.le_zero, card_eq_zero] at hu
    subst P
    exact ⟨fun _ => ∅, by simp⟩
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hl hu
    have lh := Nat.le_of_mul_le_mul_right (hl.trans hu) (Nat.succ_pos _)
    have lh' := Nat.mul_le_mul_right S.card lh
    rw [Nat.mul_succ] at hl hu
    let k := min hi (P.card - lo * S.card)
    have hk : k ≤ P.card := by unfold k; omega
    obtain ⟨X,hX,hkX⟩ := exists_subset_card_eq hk
    have H := card_sdiff_add_card_eq_card hX
    rw [hkX] at H
    have hlo : lo * S.card ≤ (P \ X).card := by unfold k at H; omega
    have hhi : (P \ X).card ≤ hi * S.card := by unfold k at H; omega
    obtain ⟨B, hb, hd, hr⟩ := ih (P \ X) hlo hhi
    let C := fun i => if i = a then X else B i
    have ca : C a = X := if_pos rfl
    have cc : ∀ i ∈ S, C i = B i := by
      intro i hiS
      exact if_neg (by rintro rfl; contradiction)
    have da : ∀ i ∈ S, Disjoint X (B i) := by
      intro i hiS
      have sub := subset_biUnion_of_mem B hiS
      rw [hb] at sub
      exact disjoint_sdiff.mono_right sub
    refine ⟨C, ?_, ?_, ?_⟩
    · rw [biUnion_insert, ca, biUnion_congr (rfl : S = S) cc, hb]
      exact union_sdiff_of_subset hX
    · intro i hiS j hjS hij
      rcases mem_insert.mp hiS with rfl | hiS2 <;>
        rcases mem_insert.mp hjS with rfl | hjS2
      · exact (hij rfl).elim
      · rw [ca, cc _ hjS2]
        exact da _ hjS2
      · rw [ca, cc _ hiS2]
        exact (da _ hiS2).symm
      · rw [cc _ hiS2, cc _ hjS2]
        exact hd _ hiS2 _ hjS2 hij
    · intro i hiS
      rcases mem_insert.mp hiS with rfl | hiS
      · rw [ca, hkX]
        unfold k
        omega
      · rw [cc _ hiS]
        exact hr _ hiS
end EFX
open Finset
namespace EFX

private theorem splitQuota {d : ℕ} {J G : Type} [Fintype J] [Fintype G] [DecidableEq G]
    (P : Finset G) (L : J → Finset G) (q : ℕ) (hq : d ≤ q)
    (hl : q*Fintype.card J ≤ P.card) (hu : P.card ≤ (q+1)*Fintype.card J)
    (h : ∀ S : Finset J, S.Nonempty →
      d*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ d*Fintype.card J) :
    ∃ B : J → Finset G, univ.biUnion B = P ∧ Sep B ∧
      ∀ j, q ≤ ((B j) \ L j).card ∧ (B j).card ≤ q+1 ∧
        (P.card = q*Fintype.card J → (B j).card = q) := by
  classical
  let : Fintype (J × Fin q) := ⟨univ ×ˢ univ, fun _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  let N : J × Fin q → Finset G := fun p => P \ L p.1
  have hall : ∀ T : Finset (J × Fin q), T.card ≤ (T.biUnion N).card := by
    intro T
    by_cases ht : T.Nonempty
    · let S := T.image Prod.fst
      let D := univ.filter fun g => ∀ j ∈ S, g ∈ L j
      have lim : d*S.card + D.card ≤ d*Fintype.card J := by
        convert h S (ht.image _) using 3
        ext g
        simp [D]
      have supply : q*S.card + D.card ≤ P.card := by
        have inc := Nat.mul_le_mul_left (q-d) (card_le_univ S)
        have mq := Nat.sub_add_cancel hq
        have a := congrArg (fun n => n*S.card) mq
        have b := congrArg (fun n => n*Fintype.card J) mq
        rw [Nat.add_mul] at a b
        omega
      have sub : T ⊆ S ×ˢ (univ : Finset (Fin q)) :=
        fun p hp => mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,mem_univ _⟩
      have demand := card_le_card sub
      rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm] at demand
      have good : P \ D ⊆ T.biUnion N := by
        intro g hg
        obtain ⟨gp,gd⟩ := mem_sdiff.mp hg
        have bad : ¬ ∀ j ∈ S, g ∈ L j := fun a => gd (mem_filter.mpr ⟨mem_univ _,a⟩)
        push Not at bad
        obtain ⟨j,hj,gj⟩ := bad
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨gp,gj⟩⟩
      have := card_le_card good
      have := card_le_card_sdiff_add_card (s:=P) (t:=D)
      omega
    rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    exact Nat.zero_le _
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let A := fun j => (univ : Finset (Fin q)).image (fun a => f (j,a))
  have ac (j : J) : (A j).card = q := by
    have hi : Function.Injective (fun a => f (j,a)) :=
      fun _ _ eq => congrArg Prod.snd (inj eq)
    rw [show A j = _ from rfl, card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have ad : Sep A := by
    intro i j ne
    apply disjoint_left.mpr
    intro g gi gj
    obtain ⟨a,_,rfl⟩ := mem_image.mp gi
    obtain ⟨b,_,he⟩ := mem_image.mp gj
    exact ne (congrArg Prod.fst (inj he.symm))
  have good (j : J) : A j ⊆ P \ L j := by
    intro g hg
    obtain ⟨a,_,rfl⟩ := mem_image.mp hg
    exact hf (j,a)
  let U := univ.biUnion A
  have sub : U ⊆ P := by
    intro g hg
    obtain ⟨j,_,gj⟩ := mem_biUnion.mp hg
    exact (mem_sdiff.mp (good j gj)).1
  have uc : U.card = q*Fintype.card J := by
    unfold U
    rw [card_biUnion (fun i _ j _ hij => ad i j hij)]
    simp only [ac, sum_const, card_univ,smul_eq_mul,Nat.mul_comm]
  have rc := card_sdiff_add_card_eq_card sub
  rw [Nat.add_mul,one_mul] at hu
  obtain ⟨X,hx,dx,bx⟩ := EFX.split (univ : Finset J) (P \ U) 0 1
    (by simp) (by rw [one_mul,card_univ]; omega)
  have ax (i j : J) : Disjoint (A i) (X j) := by
    have i' : A i ⊆ U := subset_biUnion_of_mem A (mem_univ _)
    have j' := subset_biUnion_of_mem X (mem_univ j)
    rw [hx] at j'
    exact disjoint_sdiff.mono i' j'
  refine ⟨fun j => A j ∪ X j, ?_, ?_, ?_⟩
  · have h : univ.biUnion (fun j => A j ∪ X j) = U ∪ univ.biUnion X := by
      ext g
      simp [U,exists_or]
    rw [h,hx,union_sdiff_of_subset sub]
  · intro i j ne
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨ad i j ne, ax i j⟩,
       disjoint_union_right.mpr ⟨(ax j i).symm, dx i (mem_univ _) j (mem_univ _) ne⟩⟩
  intro j
  dsimp only
  have bound := (bx j (mem_univ _)).2
  have cap := card_union_le (A j) (X j)
  have sz := ac j
  have card := card_le_card (show A j ⊆ A j ∪ X j from subset_union_left)
  refine ⟨?_,by omega,?_⟩
  · rw [← sz]
    apply card_le_card
    intro g hg
    exact mem_sdiff.mpr ⟨mem_union_left _ hg,(mem_sdiff.mp (good j hg)).2⟩
  intro exactSize
  have j' := subset_biUnion_of_mem X (mem_univ j)
  rw [hx] at j'
  have := card_le_card j'
  omega


variable {I J G : Type} [Fintype I] [Fintype J] [Fintype (I ⊕ J)] [Fintype G] [DecidableEq G]

private theorem quotaAux (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hr : 0 < Fintype.card J) (A : I → Finset G) (ha : Sep A)
    (hf : Fair (fun i => v (.inl i)) A)
    (hb : ∀ i, ((A i).card - 1)*Fintype.card J ≤ (pool A).card)
    (hs : ∀ i, ∀ X ⊆ pool A, X.card * Fintype.card J < (pool A).card →
      v (.inl i) X ≤ v (.inl i) (A i))
    (q : ℕ) (eq : q = (pool A).card / Fintype.card J)
    (B : J → Finset G) (hp : univ.biUnion B = pool A) (hd : Sep B)
    (hc : ∀ j, q ≤ ((B j) \ L j).card ∧ (B j).card ≤ q+1 ∧
      ((pool A).card = q*Fintype.card J → (B j).card = q)) :
    ∃ C, Sep C ∧ Fair v C ∧ pool C = ∅ := by
  let C : I ⊕ J → Finset G := Sum.elim A B
  have sub : ∀ j, B j ⊆ pool A := by
    intro j x hx
    rw [← hp]
    exact mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  have cross : ∀ i j, Disjoint (A i) (B j) := by
    intro i j
    refine disjoint_left.mpr ?_
    intro x hx hx'
    exact (mem_sdiff.mp (sub j hx')).2 (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i j h
    cases i <;> cases j
    · exact ha _ _ (fun H => h (congrArg Sum.inl H))
    · exact cross _ _
    · exact (cross _ _).symm
    · exact hd _ _ (fun H => h (congrArg Sum.inr H))
  · intro i j g hg
    cases i <;> cases j
    · exact hf _ _ _ hg
    · rename_i i j
      change g ∈ B j at hg
      apply hs i ((B j).erase g) ((erase_subset _ _).trans (sub j))
      rw [card_erase_of_mem hg]
      have hle : q*Fintype.card J ≤ (pool A).card := by rw [eq]; exact Nat.div_mul_le_self _ _
      have hpos := card_pos.mpr (show (B j).Nonempty from ⟨g,hg⟩)
      rcases hle.eq_or_lt with he|hlt
      · have h := (hc j).2.2 he.symm
        exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (show (B j).card - 1 < q by omega) hr) he
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show (B j).card - 1 ≤ q by
        have := (hc j).2.1
        omega)) hlt
    · rename_i i j
      apply hu
      change ((A j).erase g).card ≤ (B i \ L i).card
      change g ∈ A j at hg
      rw [card_erase_of_mem hg]
      apply le_trans _ (hc i).1
      rw [eq]
      exact (Nat.le_div_iff_mul_le hr).mpr (hb j)
    · rename_i i j
      apply hu
      change ((B j).erase g).card ≤ (B i \ L i).card
      change g ∈ B j at hg
      rw [card_erase_of_mem hg]
      have := (hc j).2.1
      have := (hc i).1
      omega
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply (mem_sdiff.mp hx).2
    by_cases h : x ∈ univ.biUnion A
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨.inl i, mem_univ _, hi⟩
    · have hx' : x ∈ pool A := mem_sdiff.mpr ⟨mem_univ _, h⟩
      rw [← hp] at hx'
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx'
      exact mem_biUnion.mpr ⟨.inr j, mem_univ _, hj⟩

private theorem quotaEnd {d : ℕ} (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hall : ∀ S : Finset J, S.Nonempty →
      d*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ d*Fintype.card J)
    (hr : 0 < Fintype.card J) (A : I → Finset G) (ha : Sep A)
    (hf : Fair (fun i => v (.inl i)) A)
    (hl : d*Fintype.card J ≤ (pool A).card)
    (hb : ∀ i, ((A i).card - 1)*Fintype.card J ≤ (pool A).card)
    (hs : ∀ i, ∀ X ⊆ pool A, X.card * Fintype.card J < (pool A).card →
      v (.inl i) X ≤ v (.inl i) (A i)) :
    ∃ C, Sep C ∧ Fair v C ∧ pool C = ∅ := by
  let q := (pool A).card / Fintype.card J
  have hq : d ≤ q := (Nat.le_div_iff_mul_le hr).mpr hl
  have hmin : q*Fintype.card J ≤ (pool A).card := Nat.div_mul_le_self _ _
  have hmax : (pool A).card ≤ (q+1)*Fintype.card J := by
    have h := Nat.div_add_mod (pool A).card (Fintype.card J)
    have rem := Nat.mod_lt (pool A).card hr
    rw [Nat.mul_comm] at h
    rw [Nat.add_mul, one_mul]
    unfold q
    omega
  obtain ⟨B,hp,hd,hc⟩ := splitQuota (pool A) L q hq hmin hmax hall
  exact quotaAux v L hu hr A ha hf hb hs q rfl B hp hd hc

/-- Single interval with exception allowance b−1. -/
theorem deepHall {b : ℕ} [Nonempty I] (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hm : ∀ i : I, Monotone (v (.inl i)))
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hall : ∀ S : Finset J, S.Nonempty →
      (b-1)*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ (b-1)*Fintype.card J)
    (hr : 0 < Fintype.card J) (hb : 3 ≤ b)
    (hl : b*Fintype.card I + (b-1)*Fintype.card J ≤ Fintype.card G +
      (if b ≤ Fintype.card J + 2 then 1 else 0))
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*Fintype.card J + b) :
    ∃ C, Sep C ∧ Fair v C ∧ pool C = ∅ := by
  obtain ⟨A,ha,hf,low,bd,hs⟩ := prepareDeepCap _ hm hr hb hl hc
  exact quotaEnd v L hu hall hr A ha hf low bd hs

/-- Join consecutive cap intervals with a common exception allowance of two. -/
theorem joinedHall {b : ℕ} [Nonempty I] (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hm : ∀ i : I, Monotone (v (.inl i)))
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hall : ∀ S : Finset J, S.Nonempty →
      2*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ 2*Fintype.card J)
    (hr : 0 < Fintype.card J) (hb : 3 ≤ b)
    (small : b ≤ Fintype.card J + 2)
    (bridge : (b-1)*(Fintype.card I - 1) ≤ Fintype.card J + 2)
    (hl : 3*Fintype.card I + 2*Fintype.card J ≤ Fintype.card G + 1)
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*Fintype.card J + b) :
    ∃ C, Sep C ∧ Fair v C ∧ pool C = ∅ := by
  induction b, hb using Nat.le_induction with
  | base =>
    exact deepHall (b := 3) v L hm hu hall hr le_rfl (by rw [if_pos small]; exact hl) hc
  | succ t ht ih =>
    have limit : t*(Fintype.card I - 1) ≤ Fintype.card J + 2 := by simpa using bridge
    by_cases prev : Fintype.card G ≤ Fintype.card I + (t+1)*Fintype.card J + t
    · exact ih (by omega) ((Nat.mul_le_mul_right _ (Nat.sub_le t 1)).trans limit) prev
    have lo : t.succ * Fintype.card I + (t.succ-1)*Fintype.card J ≤
        Fintype.card G + (if t.succ ≤ Fintype.card J + 2 then 1 else 0) := by
      rw [if_pos small,Nat.succ_mul,Nat.succ_sub_one]
      have ki := Fintype.card_pos (α := I)
      have eq : t*(Fintype.card I - 1) + t = t*Fintype.card I := by
        rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ki]
      rw [Nat.succ_mul] at prev
      omega
    obtain ⟨A,ha,hf,low,bd,hs⟩ := prepareDeepCap _ hm hr (show 3 ≤ t.succ by omega) lo hc
    have quota := (Nat.mul_le_mul_right (Fintype.card J) (show 2 ≤ t.succ - 1 by omega)).trans low
    exact quotaEnd v L hu hall hr A ha hf quota bd hs

end EFX

open Finset

theorem solution {I J G : Type} [Fintype I] [Fintype J] [Fintype (I ⊕ J)] [Fintype G] [DecidableEq G]
    {b : ℕ} [Nonempty I] (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hm : ∀ i : I, Monotone (v (.inl i)))
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hall : ∀ S : Finset J, S.Nonempty →
      2*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ 2*Fintype.card J)
    (hr : 0 < Fintype.card J) (hb : 3 ≤ b)
    (small : b ≤ Fintype.card J + 2)
    (bridge : (b-1)*(Fintype.card I - 1) ≤ Fintype.card J + 2)
    (hl : 3*Fintype.card I + 2*Fintype.card J ≤ Fintype.card G + 1)
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*Fintype.card J + b) :
    ∃ C : I ⊕ J → Finset G, (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ i j, ∀ g ∈ C j, v i ((C j).erase g) ≤ v i (C i)) ∧
    (univ \ univ.biUnion C) = ∅ := by
  exact EFX.joinedHall v L hm hu hall hr hb small bridge hl hc
