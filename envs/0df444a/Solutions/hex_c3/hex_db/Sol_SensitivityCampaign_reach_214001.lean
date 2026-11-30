-- Prove2me | solution 1 for SensitivityCampaign.reach_214001
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-29T07:06:32.645154+00:00
-- url     : https://prove2.me/submissions/74876a6f-6c08-4ce9-a6f0-ccf4a2b25260

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Std
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Union

set_option autoImplicit false
set_option Elab.async false

/- Source module: Gates. -/

/-! Paired ranked gates. Scalar rank zero means that no level accepts. A level
indexed by `j : Fin k` corresponds to the positive rank `j.val + 1`. -/

namespace Lean214

structure RowSpec where
  guard : Nat
  quota : Nat
  lower : Nat → Nat
  upper : Nat → Nat

structure Arena (N : Nat) where
  arrows : Fin N → Finset (Fin N)
  selector : Fin N → Fin N → Option Bool
  loopless : ∀ v, v ∉ arrows v

def readGuard (selector : Option Bool) (ranks : Bool → Nat) : Nat :=
  match selector with
  | some b => ranks b
  | none => max (ranks false) (ranks true)

def failCount {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Nat :=
  ((a.arrows v).filter fun w => s.guard ≤ readGuard (a.selector v w) (r w)).card

def rowWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Prop :=
  let d := failCount a s r v
  d ≤ s.quota ∧ s.lower d ≤ min (r v false) (r v true) ∧
    s.upper d ≤ max (r v false) (r v true)

theorem rowWins_iff {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) :
    rowWins a s r v ↔ failCount a s r v ≤ s.quota ∧
      s.lower (failCount a s r v) ≤ min (r v false) (r v true) ∧
      s.upper (failCount a s r v) ≤ max (r v false) (r v true) := Iff.rfl

def levelWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat) : Prop :=
  ∃ v, rowWins a s r v

noncomputable def gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Fin k)).filter fun j => levelWins a (recipe j) r).sup
    fun j => j.val + 1

/-- Conditions used for block growth. Stronger monotone recipe hypotheses for
one-bit upper bounds can be imposed separately. -/
structure BlockValid {k : Nat} (s : RowSpec) : Prop where
  guard_pos : 0 < s.guard
  lower_pos : ∀ d, d ≤ s.quota → 0 < s.lower d
  lower_zero_le : s.lower 0 ≤ k
  upper_zero_le : s.upper 0 ≤ k

theorem gateRank_le {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : gateRank a recipe r ≤ k := by
  classical
  unfold gateRank
  exact Finset.sup_le fun j _ => j.isLt

theorem le_gateRank_of_wins {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) (j : Fin k) (h : levelWins a (recipe j) r) :
    j.val + 1 ≤ gateRank a recipe r := by
  classical
  unfold gateRank
  exact Finset.le_sup (f := fun i : Fin k => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem gateRank_eq_zero_of_no_wins {N k : Nat} (a : Arena N)
    (recipe : Fin k → RowSpec) (r : Fin N → Bool → Nat)
    (h : ∀ j, ¬levelWins a (recipe j) r) : gateRank a recipe r = 0 := by
  classical
  unfold gateRank
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim

/-- The inclusion needed to pass between the rank and a specific winning level. -/
def LevelsNested {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec) : Prop :=
  ∀ (r : Fin N → Bool → Nat) (i j : Fin k), i ≤ j →
    levelWins a (recipe j) r → levelWins a (recipe i) r

/-- Pairwise conditions on the numeric tables, including grade monotonicity. -/
structure RecipeOrdered {k : Nat} (recipe : Fin k → RowSpec) : Prop where
  guard_anti : ∀ i j, i ≤ j → (recipe j).guard ≤ (recipe i).guard
  quota_anti : ∀ i j, i ≤ j → (recipe j).quota ≤ (recipe i).quota
  lower_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).lower d ≤ (recipe j).lower e
  upper_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).upper d ≤ (recipe j).upper e

theorem failCount_mono {N : Nat} (a : Arena N) (s t : RowSpec) (h : t.guard ≤ s.guard)
    (r : Fin N → Bool → Nat) (v : Fin N) : failCount a s r v ≤ failCount a t r v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw, hs⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw,h.trans hs⟩

theorem levelsNested_of_ordered {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (h : RecipeOrdered recipe) : LevelsNested a recipe := by
  rintro r i j hij ⟨v,hv⟩
  obtain ⟨hd,hl,hu⟩ := (rowWins_iff _ _ _ _).mp hv
  have le := failCount_mono a _ _ (h.guard_anti i j hij) r v
  exact ⟨v,le.trans (hd.trans (h.quota_anti i j hij)),
    (h.lower_mono i j hij _ _ le hd).trans hl,(h.upper_mono i j hij _ _ le hd).trans hu⟩

theorem levelWins_iff_le_gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (hn : LevelsNested a recipe) (r : Fin N → Bool → Nat) (j : Fin k) :
    levelWins a (recipe j) r ↔ j.val + 1 ≤ gateRank a recipe r := by
  classical
  refine ⟨le_gateRank_of_wins a recipe r j, ?_⟩
  intro high
  by_contra low
  have bound : gateRank a recipe r ≤ j.val := by
    unfold gateRank
    apply Finset.sup_le
    intro i hi
    have iw := (Finset.mem_filter.mp hi).2
    have hlt : i < j := lt_of_not_ge fun h => low (hn r j i h iw)
    exact hlt
  omega

@[simp] theorem readGuard_zero (sel : Option Bool) :
    readGuard sel (fun _ => 0) = 0 := by cases sel <;> rfl

theorem gateRank_zero {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) :
    gateRank a recipe (fun _ _ => 0) = 0 := by
  apply gateRank_eq_zero_of_no_wins
  rintro j ⟨v,h⟩
  obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp h
  have hp := (ok j).lower_pos _ hd
  simp at hlo
  omega

theorem isolated_failCount {N : Nat} (a : Arena N) (s : RowSpec) (hs : 0 < s.guard)
    (v : Fin N) (t : Bool → Nat) :
    failCount a s (fun w b => if w = v then t b else 0) v = 0 := by
  classical
  unfold failCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hw
  have hn : w ≠ v := by rintro rfl; exact a.loopless _ ha
  have hz : readGuard (a.selector v w) (fun b => if w = v then t b else 0) = 0 := by
    simp [hn]
  rw [hz] at hb
  omega

theorem gateRank_isolated {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) (hk : 0 < k)
    (v : Fin N) (t : Bool → Nat) (ht : ∀ b, t b = 0 ∨ t b = k) :
    gateRank a recipe (fun w b => if w = v then t b else 0) =
      if t false = k ∧ t true = k then k else 0 := by
  classical
  split_ifs with h
  · apply le_antisymm (gateRank_le _ _ _)
    let j : Fin k := ⟨k-1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    apply hj.ge.trans
    apply le_gateRank_of_wins
    refine ⟨v, ?_⟩
    rw [rowWins_iff, isolated_failCount _ _ (ok j).guard_pos]
    simpa [h.1, h.2] using And.intro (Nat.zero_le (recipe j).quota)
      (And.intro (ok j).lower_zero_le (ok j).upper_zero_le)
  · apply gateRank_eq_zero_of_no_wins
    rintro j ⟨w, hw⟩
    obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp hw
    have hp := (ok j).lower_pos _ hd
    by_cases he : w = v
    · subst w
      rcases ht false with h0 | h0
      · simp [h0] at hlo; omega
      rcases ht true with h1 | h1
      · simp [h1] at hlo; omega
      exact h ⟨h0,h1⟩
    · simp [he] at hlo
      omega

end Lean214

/- Source module: Growth. -/

/-! Recursive paired gates, block amplification, and a concrete AND restriction. -/

namespace Lean214

abbrev RowPath (N d : Nat) := Fin d → Fin N
abbrev SidePath (d : Nat) := Fin d → Bool
abbrev Coord (N d : Nat) := RowPath N d × SidePath d

/-- Reindexing from the product used by one-step transfer to the actual tree coordinates. -/
def coordSuccEquiv {N d : Nat} : Coord N (d+1) ≃ (Fin N × Bool) × Coord N d where
  toFun p := ((p.1 0,p.2 0),(Fin.tail p.1,Fin.tail p.2))
  invFun p := (Fin.cons p.1.1 p.2.1,Fin.cons p.1.2 p.2.2)
  left_inv p := by obtain ⟨u,b⟩ := p; simp
  right_inv p := by obtain ⟨⟨v,s⟩,u,b⟩ := p; simp

def childInput {N d : Nat} (x : Coord N (d+1) → Bool) (v : Fin N) (b : Bool)
    (p : Coord N d) : Bool := x (Fin.cons v p.1,Fin.cons b p.2)

/-- The empty path is the address of the unique bit at the bottom. -/
def emptyPath {α : Type} : Fin 0 → α := Fin.elim0

noncomputable def rankAt {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec) :
    (d : Nat) → (Coord N d → Bool) → Nat
  | 0, x => if x (emptyPath, emptyPath) then k else 0
  | d+1, x => gateRank a (recipes d) fun v b =>
      rankAt a recipes d fun p => x (Fin.cons v p.1, Fin.cons b p.2)

noncomputable def stageFunction {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (d : Nat) (x : Coord N d → Bool) : Bool :=
  decide (0 < rankAt a recipes d x)

theorem rankAt_le {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (d : Nat) (x : Coord N d → Bool) : rankAt a recipes d x ≤ k := by
  cases d with
  | zero => simp [rankAt]; split <;> omega
  | succ d => exact gateRank_le _ _ _

theorem rankAt_zero {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (d : Nat) :
    rankAt a recipes d (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rankAt,ih]
    exact gateRank_zero a _ (ok d)

/-- Retain a single row at each depth, varying its socket paths independently. -/
def slice {N d : Nat} (w : RowPath N d) (z : SidePath d → Bool) (p : Coord N d) : Bool :=
  if p.1 = w then z p.2 else false

private theorem cons_eq_path_iff {α : Type} {d : Nat} (a : α) (p : Fin d → α)
    (w : Fin (d+1) → α) :
    Fin.cons a p = w ↔ a = w 0 ∧ p = Fin.tail w := by
  calc
    _ ↔ Fin.cons a p = Fin.cons (w 0) (Fin.tail w) := by rw [Fin.cons_self_tail]
    _ ↔ _ := Fin.cons_inj

theorem rankAt_slice {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (hk : 0 < k)
    (d : Nat) (w : RowPath N d) (z : SidePath d → Bool) :
    rankAt a recipes d (slice w z) = if ∀ b, z b = true then k else 0 := by
  classical
  induction d with
  | zero =>
    have all : (∀ b, z b = true) ↔ z emptyPath = true :=
      ⟨fun h => h _, fun h b => by simpa [Subsingleton.elim b emptyPath] using h⟩
    have ew : (emptyPath : RowPath N 0) = w := Subsingleton.elim _ _
    simp [rankAt,slice,ew,all]
  | succ d ih =>
    let t := fun b : Bool => if ∀ p, z (Fin.cons b p) = true then k else 0
    have table : (fun v b => rankAt a recipes d fun p : Coord N d =>
        slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
        fun v b => if v = w 0 then t b else 0 := by
      funext v b
      by_cases hv : v = w 0
      · have child : (fun p : Coord N d => slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
            slice (Fin.tail w) (fun p => z (Fin.cons b p)) := by
          funext p
          simp [slice,cons_eq_path_iff,hv]
        rw [child, ih]
        simp [hv,t]
      · have child : (fun p : Coord N d => slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
            fun _ => false := by
          funext p
          simp [slice,cons_eq_path_iff,hv]
        rw [child,rankAt_zero a recipes ok]
        simp [hv]
    have th (b : Bool) : t b = 0 ∨ t b = k := by
      dsimp [t]
      split <;> simp
    have tk (b : Bool) : t b = k ↔ ∀ p, z (Fin.cons b p) = true := by
      simp [t, Ne.symm (Nat.ne_of_gt hk)]
    have all : (t false = k ∧ t true = k) ↔ ∀ b, z b = true := by
      rw [tk,tk,Fin.forall_fin_succ_pi]
      exact ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2,
        fun h => ⟨h false,h true⟩⟩
    rw [rankAt,table,gateRank_isolated _ _ (ok d) hk _ t th]
    simp only [all]

def flip {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I) (i : I) : Bool :=
  if i ∈ B then !(x i) else x i

theorem childInput_flip_singleton {N d : Nat} (x : Coord N (d+1) → Bool)
    (v w : Fin N) (b c : Bool) (p : Coord N d) :
    childInput (flip x {(Fin.cons w p.1, Fin.cons c p.2)}) v b =
      if v = w ∧ b = c then flip (childInput x v b) {p} else childInput x v b := by
  classical
  funext q
  obtain ⟨ur,us⟩ := q
  obtain ⟨wr,ws⟩ := p
  by_cases hv : v = w <;> by_cases hb : b = c <;>
    simp [childInput,flip,hv,hb,Fin.cons_inj,Prod.mk.injEq]

def sensitivityAt {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Nat :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : Nat := by
  classical
  exact Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Nat := by
  classical
  exact Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x) then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : Nat := by
  classical
  exact Finset.univ.sup (blockSensitivityAt f)

def rowBlock {N d : Nat} (w : RowPath N d) : Finset (Coord N d) :=
  Finset.univ.map ⟨fun b => (w,b), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_rowBlock {N d : Nat} (w : RowPath N d) (p : Coord N d) :
    p ∈ rowBlock w ↔ p.1 = w := by
  obtain ⟨u,b⟩ := p
  change (u,b) ∈ Finset.map _ Finset.univ ↔ u = w
  constructor
  · intro h
    obtain ⟨t, _, he⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst he).symm
  · rintro rfl
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

theorem card_rowBlock {N d : Nat} (w : RowPath N d) : (rowBlock w).card = 2 ^ d := by
  simp [rowBlock, SidePath]

theorem rowBlock_ne {N d : Nat} {v w : RowPath N d} (hn : v ≠ w) :
    Disjoint (rowBlock v) (rowBlock w) := by
  refine Finset.disjoint_left.mpr fun p hv hw => hn ?_
  exact ((mem_rowBlock _ _).mp hv).symm.trans ((mem_rowBlock _ _).mp hw)

private theorem rowBlock_injective {N d : Nat} : Function.Injective (@rowBlock N d) := by
  intro v w h
  let b : SidePath d := fun _ => false
  have hm : (v,b) ∈ rowBlock v := (mem_rowBlock _ _).mpr rfl
  exact (mem_rowBlock _ _).mp (h ▸ hm)

theorem stageFunction_zero {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (d : Nat) :
    stageFunction a recipes d (fun _ => false) = false := by
  simp [stageFunction,rankAt_zero a recipes ok]

theorem flip_zero_rowBlock {N d : Nat} (w : RowPath N d) :
    flip (fun _ => false) (rowBlock w) = slice w (fun _ => true) := by
  funext p
  simp [flip,slice]

theorem stageFunction_blockSensitivityAt {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (d : Nat) :
    N ^ d ≤ blockSensitivityAt (stageFunction a recipes d) (fun _ => false) := by
  classical
  let blocks := (Finset.univ : Finset (RowPath N d)).image rowBlock
  have hcard : blocks.card = N ^ d := by
    simp [blocks,Finset.card_image_of_injective _ rowBlock_injective,RowPath]
  have disj : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B := by
    rintro A hA B hB hab
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact rowBlock_ne fun e => hab (congrArg _ e)
  have sensitive : ∀ B ∈ blocks, B.Nonempty ∧
      stageFunction a recipes d (flip (fun _ => false) B) ≠
        stageFunction a recipes d (fun _ => false) := by
    intro B hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨⟨(w, fun _ => false), (mem_rowBlock _ _).mpr rfl⟩, ?_⟩
    simp [flip_zero_rowBlock,stageFunction,rankAt_slice a recipes ok hk,hk,rankAt_zero a recipes ok]
  let score (S : Finset (Finset (Coord N d))) := if
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ stageFunction a recipes d (flip (fun _ => false) B) ≠
          stageFunction a recipes d (fun _ => false)) then S.card else 0
  have hscore : score blocks = blocks.card := if_pos ⟨disj,sensitive⟩
  calc
    N^d = blocks.card := hcard.symm
    _ = score blocks := hscore.symm
    _ ≤ Finset.univ.sup score := Finset.le_sup (f := score) (Finset.mem_univ blocks)
    _ ≤ blockSensitivityAt (stageFunction a recipes d) (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.sup_mono_fun
      intro S _
      dsimp only [score]
      split_ifs <;> simp_all

theorem stageFunction_blockSensitivity {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (d : Nat) :
    N ^ d ≤ blockSensitivity (stageFunction a recipes d) :=
  (stageFunction_blockSensitivityAt a recipes ok hk d).trans
    (Finset.le_sup (s := Finset.univ) (Finset.mem_univ (fun _ => false)))

private theorem flip_on_slice {N d : Nat} (w : RowPath N d) (b : SidePath d) :
    flip (slice w (fun _ => true)) {(w,b)} = slice w (fun c => decide (c ≠ b)) := by
  funext p
  obtain ⟨v,c⟩ := p
  by_cases hv : v = w <;> by_cases hc : c = b <;> simp [flip,slice,hv,hc]

theorem stageFunction_sensitivity {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (hn : 0 < N) (d : Nat) :
    2 ^ d ≤ sensitivity (stageFunction a recipes d) := by
  classical
  let w : RowPath N d := fun _ => ⟨0,hn⟩
  let x := slice w (fun _ => true)
  have hacc : stageFunction a recipes d x = true := by
    simp [x,stageFunction,rankAt_slice a recipes ok hk,hk]
  have hsub : rowBlock w ⊆ Finset.univ.filter
      (fun i => stageFunction a recipes d (flip x {i}) ≠ stageFunction a recipes d x) := by
    rintro ⟨v,b⟩ hp
    obtain rfl : v = w := (mem_rowBlock _ _).mp hp
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hacc]
    change stageFunction a recipes d (flip (slice w (fun _ => true)) {(w,b)}) ≠ true
    rw [flip_on_slice]
    simp [stageFunction,rankAt_slice a recipes ok hk]
  calc
    2^d = (rowBlock w).card := (card_rowBlock w).symm
    _ ≤ sensitivityAt (stageFunction a recipes d) x := Finset.card_le_card hsub
    _ ≤ sensitivity (stageFunction a recipes d) :=
      Finset.le_sup (s := Finset.univ) (Finset.mem_univ x)


theorem stageFunction_sensitivity_unbounded {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (hn : 0 < N) (m : Nat) :
    m < sensitivity (stageFunction a recipes m) :=
  m.lt_two_pow_self.trans_le (stageFunction_sensitivity a recipes ok hk hn m)

end Lean214

/- Source module: Profile. -/

namespace Lean214

open scoped Classical

/-- Coordinates whose flip takes an input into the indicated rank interval. -/
noncomputable def rising {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) (j : ℕ) : Finset I :=
  Finset.univ.filter fun c => j + 1 ≤ rank (flip x {c})

noncomputable def falling {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) (i : ℕ) : Finset I :=
  Finset.univ.filter fun c => rank (flip x {c}) < i + 1

/-- All profile indices are zero-based; the rank of an input is shifted by one
so that rank zero is the inactive input and level i corresponds to rank i+1. -/
def BoundsProfile {I : Type} [Fintype I] (k : ℕ) (rank : (I → Bool) → ℕ)
    (up down : ℕ → ℕ → ℕ) : Prop :=
  (∀ x i j, i ≤ j → j < k → rank x < i + 1 → (rising rank x j).card ≤ up i j) ∧
  (∀ x i j, i ≤ j → j < k → rank x = j + 1 → (falling rank x i).card ≤ down i j)

theorem rising_antitone {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) {c j : ℕ} (hc : c ≤ j) :
    rising rank x j ⊆ rising rank x c := by
  intro p hp
  simp only [rising, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem falling_monotone {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) {i a : ℕ} (ha : i ≤ a) :
    falling rank x i ⊆ falling rank x a := by
  intro p hp
  simp only [falling, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem BoundsProfile.mono {I : Type} [Fintype I] {k : ℕ} {rank : (I → Bool) → ℕ}
    {up down up' down' : ℕ → ℕ → ℕ} (H : BoundsProfile k rank up down)
    (hU : ∀ i j, i ≤ j → j < k → up i j ≤ up' i j)
    (hD : ∀ i j, i ≤ j → j < k → down i j ≤ down' i j) :
    BoundsProfile k rank up' down' :=
  ⟨fun x i j hij hj hx => (H.1 x i j hij hj hx).trans (hU i j hij hj),
    fun x i j hij hj hx => (H.2 x i j hij hj hx).trans (hD i j hij hj)⟩

theorem BoundsProfile.up_of_interval {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a c j : ℕ}
    (hia : i ≤ a) (hac : a ≤ c) (hcj : c ≤ j) (hj : j < k)
    (hx : rank x < i + 1) : (rising rank x j).card ≤ up a c :=
  (Finset.card_le_card (rising_antitone rank x hcj)).trans
    (H.1 x a c hac (hcj.trans_lt hj) (by omega))

theorem BoundsProfile.down_of_interval {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a j : ℕ}
    (hia : i ≤ a) (haj : a ≤ j) (hj : j < k) (hx : rank x = j + 1) :
    (falling rank x i).card ≤ down a j :=
  (Finset.card_le_card (falling_monotone rank x hia)).trans
    (H.2 x a j haj hj hx)

/-- A non-exact downward crossing can use any envelope above the exact loss bounds. -/
theorem BoundsProfile.down_of_envelope {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a c v : ℕ}
    (hia : i ≤ a) (hac : a ≤ c) (hcv : c + 1 ≤ rank x) (hv : rank x ≤ k)
    (hBound : ∀ t, c ≤ t → t < k → down a t ≤ v) :
    (falling rank x i).card ≤ v := by
  let j := rank x - 1
  have hcj : c ≤ j := by dsimp [j]; omega
  have hj : j < k := by dsimp [j]; omega
  have hEq : rank x = j + 1 := by dsimp [j]; omega
  exact (H.down_of_interval x hia (hac.trans hcj) hj hEq).trans (hBound j hcj hj)

theorem BoundsProfile.of_base {N k : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    {up down : ℕ → ℕ → ℕ}
    (hu : ∀ i j, i ≤ j → j < k → 1 ≤ up i j)
    (hd : ∀ i, i < k → 1 ≤ down i (k - 1)) :
    BoundsProfile k (rankAt a recipes 0) up down := by
  have hcard (s : Finset (Coord N 0)) : s.card ≤ 1 := by
    have hEq : Fintype.card (Coord N 0) = 1 := by
      simp [Coord, RowPath, SidePath, Fintype.card_prod, Fintype.card_fun]
    exact (Finset.card_le_univ _).trans (le_of_eq hEq)
  constructor
  · intro x i j hij hj _
    exact (hcard _).trans (hu i j hij hj)
  · intro x i j hij hj hr
    simp only [rankAt] at hr
    split at hr
    · have heq : j = k - 1 := by omega
      exact (hcard _).trans (by simpa [heq] using hd i (hij.trans_lt hj))
    · omega

theorem BoundsProfile.sensitivity_le {I : Type} [Fintype I] [decI : DecidableEq I] {rank : (I → Bool) → ℕ}
    {k C : ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (hk : 0 < k) (hr : ∀ x, rank x ≤ k)
    (hU : up 0 0 ≤ C) (hD : ∀ j < k, down 0 j ≤ C) :
    sensitivity (fun x => decide (0 < rank x)) ≤ C := by
  classical
  unfold sensitivity
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  unfold sensitivityAt
  have hflip (c : I) : @flip I decI x {c} = @flip I (Classical.decEq I) x {c} :=
    congrArg (fun dec => @flip I dec x {c}) (Subsingleton.elim _ _)
  by_cases hx : rank x = 0
  · have heq : (Finset.univ.filter fun c =>
        decide (0 < rank (flip x {c})) ≠ decide (0 < rank x)) = rising rank x 0 := by
      ext c
      simp only [rising, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add]
      rw [hx]
      simp [Nat.one_le_iff_ne_zero, hflip]
    rw [heq]
    exact (H.1 x 0 0 le_rfl hk (by omega)).trans hU
  · let j := rank x - 1
    have hj : j < k := by dsimp [j]; have h := hr x; omega
    have hEq : rank x = j + 1 := by dsimp [j]; omega
    have hpos : 0 < rank x := by omega
    have heq : (Finset.univ.filter fun c =>
        decide (0 < rank (flip x {c})) ≠ decide (0 < rank x)) = falling rank x 0 := by
      ext c
      simp [falling, hpos, hflip]
    rw [heq]
    exact (H.2 x 0 j (Nat.zero_le _) hj hEq).trans (hD j hj)

/-- Taking the positivity test at the root turns a directional profile into a
global sensitivity bound. -/
theorem BoundsProfile.stageFunction_le {N k d C : ℕ} {a : Arena N}
    {recipes : ℕ → Fin k → RowSpec} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k (rankAt a recipes d) up down) (hk : 0 < k)
    (hU : up 0 0 ≤ C) (hD : ∀ j < k, down 0 j ≤ C) :
    sensitivity (stageFunction a recipes d) ≤ C := by
  unfold stageFunction
  exact BoundsProfile.sensitivity_le H hk (rankAt_le a recipes d) hU hD

end Lean214

/- Source module: NumericData. -/

/-! Integer data for the four-stage 401-group, 15-row separation. Table indices are
zero based. A physical scalar rank `r` reaches level `i` precisely if `i+1 ≤ r`. -/
namespace Lean214.Numeric

structure Entry where
  guard : Nat
  lower : Array Nat
  upper : Array Nat
  deriving Inhabited, Repr

def Entry.quota (e : Entry) : Nat := e.lower.size - 1
def Entry.lo (e : Entry) (d : Nat) : Nat := e.lower.getD d 22
def Entry.hi (e : Entry) (d : Nat) : Nat := e.upper.getD d 22

structure Profile where
  upData : Nat
  downData : Nat
  deriving Inhabited, Repr

def pairIndex (i j : Nat) : Nat := i*(45-i)/2 + (j-i)
def fieldAt (data width index : Nat) : Nat := ((data >>> (width*index)) &&& ((1 <<< width)-1))
def signedAt (data width index : Nat) : Int := (fieldAt data width index : Int) - ((1 <<< (width-1) : Nat) : Int)
def Profile.up (p : Profile) (i j : Nat) : Nat := fieldAt p.upData 80 (pairIndex i j)
def Profile.down (p : Profile) (i j : Nat) : Nat := fieldAt p.downData 80 (pairIndex i j)

def entries : Array (Array Entry) := #[
#[⟨6, #[6,6,6,6,6,6], #[6,6,6,6,6,6]⟩,⟨6, #[6,6,6,6,6], #[6,6,6,6,6]⟩,⟨6, #[6,6,7,8], #[6,6,8,8]⟩,⟨6, #[6,6,7,8], #[6,6,8,9]⟩,⟨6, #[6,6,8], #[6,6,8]⟩,⟨6, #[7,7,8], #[7,8,8]⟩,⟨6, #[7,7], #[7,8]⟩,⟨6, #[7,7], #[8,8]⟩,⟨6, #[7,8], #[8,8]⟩,⟨6, #[7], #[8]⟩,⟨6, #[8], #[8]⟩,⟨6, #[8], #[11]⟩,⟨6, #[8], #[13]⟩,⟨4, #[13], #[13]⟩,⟨3, #[13], #[14]⟩,⟨3, #[15], #[15]⟩,⟨2, #[16], #[16]⟩,⟨1, #[16], #[16]⟩,⟨0, #[16], #[16]⟩,⟨0, #[16], #[16]⟩,⟨0, #[16], #[16]⟩,⟨0, #[16], #[16]⟩],
#[⟨10, #[11,11,11,11,11,11,11,11], #[11,11,11,11,11,11,11,11]⟩,⟨10, #[12,12,12,12,12], #[12,12,12,12,12]⟩,⟨10, #[12,12,12,12], #[12,12,12,12]⟩,⟨10, #[12,12,12,13], #[12,12,12,13]⟩,⟨10, #[12,12,12,13], #[12,12,13,13]⟩,⟨10, #[12,12,13,13], #[12,13,13,13]⟩,⟨10, #[12,12,13,13], #[12,13,13,14]⟩,⟨10, #[12,12,13], #[12,13,13]⟩,⟨10, #[12,13], #[13,13]⟩,⟨10, #[12,13], #[13,14]⟩,⟨10, #[12], #[13]⟩,⟨10, #[13], #[13]⟩,⟨10, #[13], #[15]⟩,⟨8, #[15], #[15]⟩,⟨5, #[16], #[16]⟩,⟨2, #[16], #[17]⟩,⟨2, #[17], #[17]⟩,⟨1, #[18], #[18]⟩,⟨0, #[18], #[18]⟩,⟨0, #[18], #[18]⟩,⟨0, #[18], #[18]⟩,⟨0, #[18], #[18]⟩],
#[⟨11, #[12,12,12,13], #[12,12,13,13]⟩,⟨11, #[12,12,12,13], #[12,12,13,14]⟩,⟨11, #[12,12,13,13], #[12,12,13,14]⟩,⟨11, #[12,12,13,13], #[12,12,13,15]⟩,⟨11, #[12,12,13,13], #[12,13,13,15]⟩,⟨11, #[12,12,13,13], #[12,13,13,17]⟩,⟨11, #[12,12,13], #[12,13,13]⟩,⟨11, #[12,12,14], #[12,13,14]⟩,⟨11, #[12,12,15], #[13,13,15]⟩,⟨11, #[12,12,15], #[13,13,16]⟩,⟨11, #[12,13,16], #[13,13,16]⟩,⟨11, #[12,13], #[13,13]⟩,⟨11, #[12], #[13]⟩,⟨11, #[13], #[13]⟩,⟨11, #[13], #[14]⟩,⟨8, #[14], #[14]⟩,⟨7, #[16], #[16]⟩,⟨7, #[16], #[17]⟩,⟨4, #[17], #[17]⟩,⟨2, #[17], #[17]⟩,⟨1, #[18], #[18]⟩,⟨0, #[18], #[18]⟩],
#[⟨14, #[14,14,14,14,14,14,14], #[14,14,14,14,14,14,14]⟩,⟨13, #[14,14,14,14,14], #[14,14,14,14,14]⟩,⟨13, #[14,14,14,15], #[14,14,15,15]⟩,⟨13, #[14,14,15], #[14,15,15]⟩,⟨13, #[14,15], #[15,15]⟩,⟨13, #[15,15], #[15,16]⟩,⟨13, #[15], #[15]⟩,⟨13, #[15], #[16]⟩,⟨11, #[16], #[16]⟩,⟨11, #[17], #[17]⟩,⟨11, #[17], #[18]⟩,⟨9, #[17], #[18]⟩,⟨7, #[18], #[18]⟩,⟨6, #[18], #[18]⟩,⟨0, #[19], #[20]⟩,⟨0, #[20], #[20]⟩,⟨0, #[21], #[21]⟩,⟨0, #[21], #[21]⟩,⟨0, #[21], #[21]⟩,⟨0, #[21], #[21]⟩,⟨0, #[21], #[21]⟩,⟨0, #[21], #[21]⟩]
]
def entry (t i : Nat) : Entry := (entries.getD t #[]).getD i default

def profiles : Array Profile := #[
⟨0xd2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d02000000000d2f52fe7d0200000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc000000000d305343dadd00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc00000000007b29b0c5fc000000000cba56d1d0e8000000000ea7f481993700000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a000000000cba56d1d0e8000000000cba56d1d0e80000000010a6dee69b7500000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a000000000bca23090173000000000bca23090173000000000d31538938b800000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a000000000bca23090173000000000bca23090173000000000d31538938b8000000000d31538938b800000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a00000000003e8e28122a000000000bca23090173000000000bca23090173000000000d31538938b8000000000d31538938b8000000000d31538938b8000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000d4f7da2824c000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000002e9f1298b000000000d4f7da2824c000000000d4f7da2824c00000000000114e70e8e00000000000114e70e8e00000000000114e70e8e00000000000114e70e8e00000000000114e70e8e00000000000114e70e8e000000000001167053f5000000000001167053f5000000000001167053f5000000000001167053f5000000000001167053f5000000000001167053f5000000000001167053f5000000000001167053f500000000003a800a159b000000000d4f7da2824c0000000027ee78e786e3000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000b3231f34000000000000b3231f340000000027ee78e786e3000000002b1e9cdf0f2b000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000b3231f34000000000000b3231f3400000000000219695d9b0000000003323d60e5e300000000596caa92876a000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000b3231f34000000000000b3231f3400000000000219695d9b0000000003323d60e5e3000000000993eb9634db00000000950982c562c0000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000b3231f34000000000000b3231f3400000000000219695d9b0000000003323d60e5e3000000000993eb9634db000000000ff599cb83d200000001850dbdf0bba6000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000107e9750000000000000b3231f34000000000000b3231f3400000000000219695d9b0000000003323d60e5e3000000000993eb9634db000000000ff599cb83d2000000001cb78fefe35a000000029c2b26f556e2,
0x2386f26fc100000000002386f26fc10000000000000000000000000000002386f26fc1000000000000000000000000000000000000000000000000002386f26fc100000000000000000000000000000000000000000000000000000000000000000000002386f26fc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002386f26fc1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6066990ac850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020deb3303a3d7a0000001e37e425ab841500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e37e425ab841500000020850085a91b88000000020eb537f0e2a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020eb537f0e2a5000000028fbfaf4a70770000001329854b251854000000020eb537f0e2a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020eb537f0e2a5000000028fbfaf4a70770000001329854b2518540000001329854b25185400000002014c41c894ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014c41c894ca00000002014c41c894ca000000121a076649aed5000000121a076649aed500000012f0cf949ce2ba00000000b74aeea479be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b74aeea479be00000000b74aeea479be00000000b74aeea479be00000008c3a880e506c3000000099a70af383aa9000000099a70af383aa900000000b74aeea479be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b74aeea479be00000000b74aeea479be00000000b74aeea479be00000008c3a880e506c30000000912b1bcca85e90000000912b1bcca85e90000000961baf8b0050f00000000b74aeea479be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b74aeea479be00000000b74aeea479be00000000b74aeea479be00000008c3a880e506c3000000090c9062a12638000000090c9062a12638000000095578445d45ad0000000959e183099bb000000000066e5b2621df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df000000032c199c3d9f6200000000066e5b2621df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000000066e5b2621df00000002db213d34e62000000003010a43d8d0b500000000064a2d26b51c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064a2d26b51c00000000064a2d26b51c00000000064a2d26b51c00000000064a2d26b51c00000000064a2d26b51c00000000064a2d26b51c00000000064a2d26b51c00000000064a2d26b51c000000002c3333ca9fb100000003010a43d8d0b5000000032bdf43bbb7fd00000000003ae3fcbf50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000002dae6e4b2febc0000000300cfeb56e95100000000003ae3fcbf50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf50000000000e0a9b1e424500000003009592d501ed00000000003ae3fcbf50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf50000000000e0a9b1e4245000000001bda523fc53b00000003005b3a531a8900000000003ae3fcbf50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf50000000000e0a9b1e4245000000001bda523fc53b000000001bda523fc53b00000002c9def9a26e1900000000003ae3fcbf50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf5000000000003ae3fcbf50000000000e0a9b1e4245000000001bda523fc53b000000001bda523fc53b000000001bda523fc53b00000002c96a489e9f50⟩,
⟨0x2c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a50000000002c9a61387a500000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb00000002ca1ac48b73c9000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000030097053c2039000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb0000000300d15dbe079d000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb000000001c161d28caeb0000000300d15dbe079d0000000300d15dbe079d000000000e46660747f5000000000e46660747f5000000000e46660747f5000000000e46660747f5000000000e46660747f5000000000e46660747f5000000000e46660747f5000000000e46660747f500000003010bb63fef010000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000307a16a2f382e0000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000307a16a2f382e0000000307a16a2f382e0000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000307a16a2f382e0000000307a16a2f382e0000000307a16a2f382e0000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000000b192e284500000000307a16a2f382e0000000307a16a2f382e0000000307a16a2f382e000000094bbc9681d288000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a000000094bbc9681d28800000009d11452408318000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000c76c08530f4c00000009d1145240831800000013c38d1fd284f7000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000009d1145240831800000013c38d1fd284f700000013c38d1fd284f7000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000000baaa7543ab5c00000013c38d1fd284f700000013c38d1fd284f7000000145c2fed039b24000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000000baaa7543ab5c00000013c38d1fd284f700000013c38d1fd284f7000000145c2fed039b240000002039b447cc4307000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000000baaa7543ab5c000000022f0a9ca96078000000022f0a9ca96078000000145c2fed039b240000002039b447cc430700000021eec426c5a5c4000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000000baaa7543ab5c000000022f0a9ca96078000000022f0a9ca96078000000022f5c3309ebac0000002039b447cc430700000021eec426c5a5c400000021eec426c5a5c4000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000000baaa7543ab5c000000022f0a9ca96078000000022f0a9ca96078000000022f5c3309ebac000000022f5c3309ebac00000003a40df0d02bfc00000003a40df0d02bfc0000005aaa3f41b2f534000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000003c05ed89b000000000028cb30459a000000000028cb30459a000000000028cb30459a00000000ba58dee3202800000000baaa7543ab5c000000022f0a9ca96078000000022f0a9ca96078000000022f5c3309ebac000000022f5c3309ebac00000003a40df0d02bfc00000003a40df0d02bfc000000068d1fd5fc21680000007427431e3fbb2c,
0x1f01b1f18bfee8cc00001f01b1f18bfee8cc0000000000000000000000001f01b1f18bfee8cc000000000000000000000000000000000000000000001f01b1f18bfee8cc00000000000000000000000000000000000000000000000000000000000000000199270d81d0b59c0000000000000000000000000000000000000000000000000000000000000000122b8daf1fc3446400000102f3759193fa6c00000000000000000000000000000000000000000000000000000000000000000102f3759193fa6c00000721bbde7f6aa080000000ad8454dc87db02000000000000000000000000000000000000000000000000000000000000000000ad8454dc87db02000000ad8454dc87db020000045e92c6999ac4f000000074e0f21a540fac00000000000000000000000000000000000000000000000000000000000000000074e0f21a540fac00000074e0f21a540fac00000420f2caa9080f460000045083e609f47dd800000029bee912b453dc00000000000000000000000000000000000000000000000000000000000000000029bee912b453dc00000029bee912b453dc00000029bee912b453dc0000003b5ac39d42175d00000221fd758076c4ea0000000176d2ecca51b40000000000000000000000000000000000000000000000000000000000000000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b4000000b93947f578becc0000000176d2ecca51b40000000000000000000000000000000000000000000000000000000000000000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b4000000b829ca109d554d000000b900923ef089320000000176d2ecca51b40000000000000000000000000000000000000000000000000000000000000000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b40000000176d2ecca51b4000000a6c70d98f82036000000af1c530cf4ccb0000000af69a42d5d4228000000001519c5cda1f6000000000000000000000000000000000000000000000000000000000000000000001519c5cda1f6000000001519c5cda1f6000000001519c5cda1f6000000001519c5cda1f6000000001519c5cda1f60000009cc2bddd964e860000009cc2bddd964e860000009cc2bddd964e86000000a93bdc469145da000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000a93bdc469145da000000af5c54afbabfdc000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be0000000c85fb1f473b120000009cb56e5ff3cc3a000000a92e8cc8eec38e000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000033287f763c1410000009cb56e5ff3cc3a000000a92e8cc8eec38e000000a30e145fc5498c000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000033287f763c141000000000cdcb64c43be000000a92e8cc8eec38e000000a30e145fc5498c000000af4f0532183d90000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be00000002e18f985b07ff000000000cdcb64c43be0000009f8a214202907b00000005b6427a69cc40000000af4f0532183d90000000a2aaa6315929e6000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be00000002e18f985b07ff000000000cdcb64c43be00000002e18f985b07ff00000005b6427a69cc400000009ca81ee25149ee000000a2aaa6315929e6000000af498f2a1c24a3000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be00000002e18f985b07ff000000000cdcb64c43be00000002e18f985b07ff00000005b6427a69cc40000000000cdcb64c43be000000a2aaa6315929e6000000af3d4c75c96541000000af41b5b475bb44000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be00000002e18f985b07ff000000000cdcb64c43be00000002e18f985b07ff00000005b6427a69cc40000000000cdcb64c43be00000006021487b1a16a00000002e18f985b07ff000000000cdcb64c43be000000a282b7b871a302000000000cdcb64c43be000000000000000000000000000000000000000000000000000000000000000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be000000000cdcb64c43be00000002e18f985b07ff000000000cdcb64c43be00000002e18f985b07ff00000005b6427a69cc40000000000cdcb64c43be00000006021487b1a16a00000002e18f985b07ff000000000cdcb64c43be00000006021487b1a16a000000a275683acf20b6⟩,
⟨0xa28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000a28279764b3cee000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000a28fc8f3edbf3a000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000af4ec6eff1d77c000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000060f25c32dbda2000000af4ec6eff1d77c000000af4ec6eff1d77c00000005c353b5e5e87800000005c353b5e5e87800000005c353b5e5e87800000005c353b5e5e87800000005c353b5e5e87800000005c353b5e5e87800000005c353b5e5e878000000af5c166d9459c800000002eea0d3d7243700000002eea0d3d7243700000002eea0d3d7243700000002eea0d3d7243700000002eea0d3d7243700000002eea0d3d7243700000002eea0d3d72437000000033f9932dfdd79000000af6965eb36dc140000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b4000000b0ea2d228ad03c0000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b4000000b0ea2d228ad03c000000b0ea2d228ad03c0000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b40000000026caa814a3b4000000b0ea2d228ad03c000000b0ea2d228ad03c0000021ebffc997d73260000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c60000000b0ea2d228ad03c0000021ebffc997d73260000023d1fa52dd246d80000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000021ebffc997d73260000023d1fa52dd246d80000023d1fa52dd246d80000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b44000004a496b2197327740000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b44000004a496b219732774000007682bfa92d7efa40000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b44000004908947aaa5ceba000007682bfa92d7efa4000007682bfa92d7efa40000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b440000007f53e77c85b04c000007682bfa92d7efa4000007682bfa92d7efa4000007bcee361f3b9bec0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b440000007f53e77c85b04c000007682bfa92d7efa4000007682bfa92d7efa4000007bcee361f3b9bec00000ac4fcd417c6cca80000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b440000007f53e77c85b04c000007682bfa92d7efa4000007682bfa92d7efa4000007bcee361f3b9bec000007bcee361f3b9bec00000f24f73369fc578c0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b440000007f53e77c85b04c0000007f67538d4c290c0000007f67538d4c290c000000d4298f19afd554000000d4298f19afd55400000128ebcaa613819c000014346b2b1be907c80000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000000e257b3842f0000000009b608633c600000000009b608633c600000002a6ad3ce9512840000002a7e3fdf5b8b440000002a7e3fdf5b8b440000007f53e77c85b04c0000007f67538d4c290c0000007f67538d4c290c000000d4298f19afd554000000d4298f19afd55400000128ebcaa613819c0000017dc172433da6a400002825ea58519c1ef4,
0x59589a4193a5379a000059589a4193a5379a00000000000000000000000059589a4193a5379a0000000000000000000000000000000000000000000059589a4193a5379a000000000000000000000000000000000000000000000000000000000000000008b24e8b46e6f200800000000000000000000000000000000000000000000000000000000000000046973c8a298f0b3d000002e0fca3c3687442000000000000000000000000000000000000000000000000000000000000000002e0fca3c368744200001b3d834beba842a6000002ce3630c560dcdc000000000000000000000000000000000000000000000000000000000000000002ce3630c560dcdc000019187004b9e2596700001a8ce62ee1a2b867c00001bbf7e6c09f49fe000000000000000000000000000000000000000000000000000000000000000001bbf7e6c09f49fe000001bbf7e6c09f49fe0000021de46d4f7cb45f40000fdf8d3fd7749cad8000009f0bb8a53c3332c000000000000000000000000000000000000000000000000000000000000000009f0bb8a53c3332c000009f0bb8a53c3332c000009f0bb8a53c3332c000009f0bb8a53c3332c00007c50bacd96bcf670000000555e1a5fbc1ad4000000000000000000000000000000000000000000000000000000000000000000555e1a5fbc1ad4000000555e1a5fbc1ad4000000555e1a5fbc1ad4000000555e1a5fbc1ad4000000555e1a5fbc1ad400002a2c66a44200f76e000000555e1a5fbc1ad4000000000000000000000000000000000000000000000000000000000000000000555e1a5fbc1ad4000000555e1a5fbc1ad4000000555e1a5fbc1ad4000000555e1a5fbc1ad4000000555e1a5fbc1ad4000025f792c6bb1a865a000027efd15328dcf76800000004cdee13e8168400000000000000000000000000000000000000000000000000000000000000000004cdee13e8168400000004cdee13e8168400000004cdee13e8168400000004cdee13e8168400000004cdee13e81684000023aec40e018410fc000023aec40e018410fc000026870d259ddef14a00000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000023aec40e018410fc000026870d259ddef14a00002a1b5022482b782800000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000026870d259ddef14a0000260626ffdb7911ad000027ecc9b1beadbf3a00000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a368000027e9c210547e870c00000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a368000027e9c210547e870c00002a1540df73cd07cc00000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a36800002684058433afb91c0000260017bd071aa151000027e6ba6eea4f4ede00000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a36800000172728feaf17d980000260017bd071aa151000027e6ba6eea4f4ede00002680fde2c98080ee00000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a36800000172728feaf17d980000260017bd071aa151000027e6ba6eea4f4ede00002460774035d40db80000251839b53e827ad000000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a36800000172728feaf17d98000023a5ad29c2f66872000023a5ad29c2f6687200000172728feaf17d9800000172728feaf17d98000025153213d45342a200000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000bab01ae243108000000002eda5d994a36800000002eda5d994a36800000172728feaf17d9800000002eda5d994a36800000002eda5d994a36800000172728feaf17d9800000172728feaf17d9800000172728feaf17d98000025122a726a240a7400000002eda5d994a36800000000000000000000000000000000000000000000000000000000000000000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a36800000002eda5d994a368000000b9a09cfd67a70100000002eda5d994a36800000002eda5d994a368000001705394213aaa9a00000002eda5d994a36800000002eda5d994a368000001705394213aaa9a000001705394213aaa9a000001705394213aaa9a000001705394213aaa9a00002508a222be85f6b6⟩,
⟨0x250b9c2963ebd4b0000001734d9ac6a088940000251524790f89e86e000001734d9ac6a08894000001756c9690575b92000025182c1a79b9209c000001734d9ac6a08894000001756c9690575b92000023a8a730685c466c000027e9b4758fb52cd8000001734d9ac6a08894000001756c9690575b92000001756c9690575b92000001756c9690575b92000027ecbc16f9e46506000001734d9ac6a08894000001756c9690575b92000001756c9690575b92000001756c9690575b92000027ecbc16f9e46506000027ecbc16f9e46506000000bc9aa3a2cd84fb000000bdaa2187a8ee7a000000bdaa2187a8ee7a000000bdaa2187a8ee7a000000bdaa2187a8ee7a000000bdaa2187a8ee7a000027efc3b864139d3400000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca000028474e82b9ba061400000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca000028474e82b9ba0614000028474e82b9ba061400000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca00000008d552588f24ca000028474e82b9ba0614000028474e82b9ba061400007b9386cc14e6f6560000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d800007b9386cc14e6f656000082809aeadfa481ac0000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d800007b9386cc14e6f656000082809aeadfa481ac0000fb54675ddbb1a0100000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d800000a5ab716977a4b34000082809aeadfa481ac0000fb54675ddbb1a01000010ea9c623409e7ef00000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d800000a5ab716977a4b34000082809aeadfa481ac0000fb54675ddbb1a01000010ea9c623409e7ef000010ea9c623409e7ef00000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000082809aeadfa481ac0000fb54675ddbb1a01000010ea9c623409e7ef000010ea9c623409e7ef000010ea9c623409e7ef00000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af80000fb54675ddbb1a01000010ea9c623409e7ef000010ea9c623409e7ef000010ea9c623409e7ef000010ea9c623409e7ef00000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af80000fb54675ddbb1a01000010ea9c623409e7ef000010ea9c623409e7ef000010ea9c623409e7ef000010ea9c623409e7ef00001afc2c203c544af900000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af8000009c331fb82e7b537000108bea4187e35fce2000108bea4187e35fce200010ea9c623409e7ef000010ea9c623409e7ef00001afc2c203c544af900001afc2c203c544af900000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af8000009c331fb82e7b537000108bea4187e35fce2000108bea4187e35fce200010ea9c623409e7ef000010ea9c623409e7ef00001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af8000009c331fb82e7b537000108bea4187e35fce2000108bea4187e35fce2000108bf46093c476f6600010ea9c623409e7ef00001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af8000009b54acca81b32a800001d0aa9920d08118800001d0aa9920d08118800001d0aa9920d08118800010ea9c623409e7ef00001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900001c31820c92a318e700000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a170000000032491c325a17000000021f153120f3d8000000021f153120f3d8000009acce77e3976348000009b10ca245d94af8000009b54acca81b32a800001d0aa9920d08118800001d0aa9920d08118800001d0aa9920d08118800001d0aa9920d0811880001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900001afc2c203c544af900001c31820c92a318e700001c31820c92a318e70,
0x1e3d978540348bb5ff8001cb9a6cf761c7ee21800f90c3905bd0e388ff0000ebe11e548268632b8000ebe11e548268632b800bb201df89702d021e8000ad82b1c314907db08000ad82b1c314907db080063ed442278e9af24280063ed442278e9af2428000637356bdc7b082708000637356bdc7b082708000637356bdc7b082708000637356bdc7b082708003cc7123238f5375de8000637356bdc7b082708000637356bdc7b082708000637356bdc7b082708000637356bdc7b08270800388bae33d292cdee38003a11769e5516cad47800022bc960d7c3b2e25800022bc960d7c3b2e25800022bc960d7c3b2e25800022bc960d7c3b2e25800022bc960d7c3b2e25800022bc960d7c3b2e258001c57943ab46841a8c000001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800099d2e9e2fbc5663b000001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df389800001453cc3b67df38980008a92685bc98cfcc0400091b8684ffdbc98f480000011d115b7fd107e80000011d115b7fd107e80000011d115b7fd107e80000011d115b7fd107e80000011d115b7fd107e80000011d115b7fd107e80000011d115b7fd107e80008238fcb996dc7d8100008238fcb996dc7d8100008c96230d6870d9046000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a80008c96230d6870d904600091ad59ad2b93ebf0c000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a80008c96230d6870d904600091ad59ad2b93ebf0c000b8933a487de4256b0000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a80000a67d2171d8bdedde000822dee16c4b3d07d4000b44913ba1a5852ed0000b7e29d2b73de9b2cc000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a80000a67d2171d8bdedde000822dee16c4b3d07d4000b44913ba1a5852ed0000b5bd89e44218b1edc000b732000e69d910ee8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000822dee16c4b3d07d40008590237e27d2341b00008c8b146a96482c00a0008653fc8b458d08dd8000a1d74e30557cd97a0000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a800083564b21f10c068480008c8b146a96482c00a00083564b21f10c068480008773ddcad3251914400091a24b0a596b3eed0000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a800083564b21f10c068480008c8b146a96482c00a00083564b21f10c068480008773ddcad3251914400091a24b0a596b3eed0000d0696d44d765cdbf4000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a8000013e17714a78666580008c8b146a96482c00a000013e17714a78666580008773ddcad3251914400091a24b0a596b3eed00008ca066eb73379f5e4000a45f16e98f797aea0000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a8000013e17714a786665800084cb5e9f62d81e46e000013e17714a786665800083564b21f10c0684800091a24b0a596b3eed00008ca066eb73379f5e4000a45f16e98f797aea00008768cf2800fc6c108000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a8000013e17714a786665800084cb5e9f62d81e46e000013e17714a786665800005458cd488401eedc00091a24b0a596b3eed00008b8e28a16e760c8040008bf01527fd5376e180008768cf2800fc6c10800099b1bdfa854b5f2fc000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a800005458cd488401eedc0008222df73f28b237980008b8e28a16e760c8040008bf01527fd5376e180008768cf2800fc6c10800099b1bdfa854b5f2fc0008c8005c7c41f7efce000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a8000000aabc34bf7835a800002a81c4bea1bd1242000000aabc34bf7835a800005458cd488401eedc000000aabc34bf7835a80008a713c735312f5b500008a713c735312f5b500008768cf2800fc6c1080008a713c735312f5b500008c8005c7c41f7efce00091973c67874291e94⟩,
⟨0x91a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00091a2142acbe62417e00005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600091ad22cd9e0ed11ba00005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c600005506497cce3b11c60008c95ec2ddaebbe2f4000a1e225f39a206ba8a00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c0008c95ec2ddaebbe2f40008c95ec2ddaebbe2f4000b7ed74eeb8822d5b600002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c0008238c5da095762abe0008238c5da095762abe00091b8317070377e1f600002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c0008238c5da095762abe0008238c5da095762abe00091b8317070377e1f600091b8317070377e1f600002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c00002b2f40f2ebf6352c0008238c5da095762abe0008238c5da095762abe00091b8317070377e1f600091b8317070377e1f600091b8317070377e1f600000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00093055fbbc1b7ccaec00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00000202f49dc9298e3a00093055fbbc1b7ccaec00093055fbbc1b7ccaec000000bf285a115c1826000000bf285a115c1826000000bf285a115c1826000000bf285a115c1826000000bf285a115c1826000000bf285a115c1826000000c037d7f63781a5000000c037d7f63781a5000000c037d7f63781a5000000c037d7f63781a5000000c037d7f63781a5000000c037d7f63781a5000000c037d7f63781a5000000c037d7f63781a50000286298e6e3587b7600093055fbbc1b7ccaec001b9101f334527660c40000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000007baa80d7d4030c0000007baa80d7d4030c001b9101f334527660c4001dc46c93d9a2ceb2d00000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000007baa80d7d4030c0000007baa80d7d4030c00000172ff82877c0924000234dda027d7d45b30003dbbc81dd7be21b4a00000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000007baa80d7d4030c0000007baa80d7d4030c00000172ff82877c0924000234dda027d7d45b3000069caa3674282d05600066e2fdf9111d1d7e500000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000007baa80d7d4030c0000007baa80d7d4030c00000172ff82877c0924000234dda027d7d45b3000069caa3674282d0560000b0476ccc07885af90010c948f3aa5c9f1fc000000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000000b6308c71db7f50000007baa80d7d4030c0000007baa80d7d4030c00000172ff82877c0924000234dda027d7d45b3000069caa3674282d0560000b0476ccc07885af900013d318a457698efdd801cd43e39f54256fd828,
0x1886a102a86d54e9ba901886a102a86d54e9ba90000000000000000000001886a102a86d54e9ba9000000000000000000000000000000000000000001886a102a86d54e9ba900000000000000000000000000000000000000000000000000000000000001886a102a86d54e9ba90000000000000000000000000000000000000000000000000000000000000000000000000000000001886a102a86d54e9ba90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f8615f9f52fc70bed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b106840be0dfe41a8014dc6a35caf7107f6010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014dc6a35caf7107f601016731a68febad47bac78016b9bdea5e7ff0e1d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b9bdea5e7ff0e1d4001c4b0f7ac2f9fb566600d3a7d5b07fc9d68c5f0016b9bdea5e7ff0e1d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b9bdea5e7ff0e1d4001c4b0f7ac2f9fb566600d3a7d5b07fc9d68c5f00d3a7d5b07fc9d68c5f0016259f3453e630eb5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016259f3453e630eb540016259f3453e630eb5400c7f113d9ac3c01acbb00c7f113d9ac3c01acbb00d13572917bca8f0ffb0007e88e5963b5258f1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e88e5963b5258f1e0007e88e5963b5258f1e0007e88e5963b5258f1e0060ce48ac0fe00defd1806a12a763df6e9b5311806a12a763df6e9b53118007e88e5963b5258f1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e88e5963b5258f1e0007e88e5963b5258f1e0007e88e5963b5258f1e0060ce48ac0fe00defd1806437467875a7b0e33f806437467875a7b0e33f8067a04444db6f53d6ad8007e88e5963b5258f1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e88e5963b5258f1e0007e88e5963b5258f1e0007e88e5963b5258f1e0060ce48ac0fe00defd18063f390388f418a4c448063f390388f418a4c44806718d7c50ea306a8b780674990d25ef386457f80004708cb52ff15ca5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00230a091302023300cb00004708cb52ff15ca5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c00004708cb52ff15ca5c001f8bae3f2a2d0181a900212e6aecc7f74a6e0f800045792c1af8765c4b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045792c1af8765c4b000045792c1af8765c4b000045792c1af8765c4b000045792c1af8765c4b000045792c1af8765c4b000045792c1af8765c4b000045792c1af8765c4b000045792c1af8765c4b0001e835d9b8c2bf48b180212e6aecc7f74a6e0f802307849e19d6976069c000028a79876cfbe71300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe713001f8929ca420165e147c0212be677dfcbaecdae4000028a79876cfbe71300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe71300009b1826a6b24359c48021296202f7a0132d4d0000028a79876cfbe71300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe71300009b1826a6b24359c4800133a5d3c5f78acc76002126dd8e0f74778cebc000028a79876cfbe71300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe71300009b1826a6b24359c4800133a5d3c5f78acc76000133a5d3c5f78acc76001ecd0c6596b35e83e88000028a79876cfbe71300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe7130000028a79876cfbe71300009b1826a6b24359c4800133a5d3c5f78acc76000133a5d3c5f78acc76000133a5d3c5f78acc76001ec8037bc65c2743260⟩
]
def pAt (t : Nat) : Profile := profiles.getD t default

def gainWitness : Array Nat := #[0x1e3731cc6d5b56d5b56d5b567988621886218762188621885c57062188621885c55a565886218862171569425092c4b12c4b12c4b12c4b12b455154551545515455154551445515455154551545515454fd3f51545515455154551545515398e63991545515455154551545515398e6398cf2f4bd2f4bd2f4bd2f4bd2f4ba2e8ba33cb82f4bd2f4bd2f4bd2f4bd2f4ba2e8ba28cb8284bd2f4bd2f4bd2f4bd2f4bd2e8ba2e88d2e08a228bd2f4bd2f4bd2f4bd2f4bd2e8ba2e88d1d88a228732f4bd2f4bd2f4bd2f4bd2f4ba2e8ba234762288a1cc5c2f4bd2f4bd2f4bd2f4bd2f4ba2e8ba23476120481cc5c114bd2f4bd2f4bd2f4bd2f4bd2e8ba2e88d1d848120311702e0b8bd2f4bd2f4bd2f4bd2f4bd2e8ba2e88d1d8481201a06818060172f4bd2f4bd2f4bd2f4bd2f4ba2e8ba23476120480681a0601800400,0x1e3731cc6d5b56d5b56d5b567988621886218762188621885c57062188621885c5595654350d4350d4350d435092d4b52d4b52d4b52d4b12b455154551545515455154551445515455154551545515454fd3f515455154551545515455153f4fd398d334cd334cd334cd334cd3348fd398cf34cd334cd334cd334cd334cbb2ece62e0b834cd334cd334cd334cd334cbb2eca4288a2284d334cd334cd334cd334cd32ecbb290a2288a1228d334cd334cd334cd334cd32ecbb290a2288751cc7334cd334cd334cd334cd334cbb2eca4288a217c731cc5c34cd334cd334cd334cd334cbb2eca4288a217c731cc5c114d334cd334cd334cd334cd32ecbb290a22885f1cc731702f0b8d334cd334cd334cd334cd32ecbb290a22885f06c1b064190601734cd334cd334cd334cd334cbb2eca4288a217c1b06c190641800400,0x1e3735cc735b66d5cd6d99f679cd621886218773588621885c17057d5a5695a5695a5654350d4350d4350d435094350d4350d4350d434ad2b50d4350d4350d4350d2b4ad14405014050140501404ff3fd143f5014050140501405013fcff450fd399014050140501405013fcff348fd398cf405014050140501404ff3fcd23f4e62e0b8405014050140501404ff3fca63f4e6284a1285014050140501405013fcff2988f3988a2288a229014050140501405013fcff2988f3988a2288a22873405014050140501404ff3fca623c62180602288a1705c405014050140501404ff3fca623c62180602288a11445115014050140501405013fcff2988f18860180332282e0b82e0b9014050140501405013fcff2988f0801d0741d2282e0b82e0b817405014050140501404ff3fca623c200741d074060b82e0b82e00000,0x1e3731cc6d5b56d59e6799e6798761d8761d8761d8761d8761d7061d8761d8761d705658761d8761d875c1595092c4b12c4b12c4b12c4b12b4b12c4b12c4b12c4b12c45514401004010040100401003f8fe3f500401004010040100400e939ce739900401004010040100400e939ce733ccf401004010040100401003a4e739ccf33cb8288a2288a2288a2288a2288a2288a2288a2284a2288a2288a2288a2288a2288a2288a22888a2287e1f87e1f87e1f8761d8761d8761d8761d87522873180601806018060180601806018060180601785e1cc5c180601806018060180601806018060180601785e11c46114601806018060180601806018060180601805e178471182f0b8601806018060180601806018060180601805e178471182f06017180601806018060180601806018060180601785e11c460bc1800400]

def lossWitness : Array Nat := #[0x3c6f1b99f1b99dafc6e676bcf710e676bcf70eb8b99daf3db8ae0ad399daf3dad2b4aca88e676bcf688a2286a125ae676bcf65a96a5a962568ab99daf3d8aa2a8aa2a8aa288ab99daf3d8aa2a8aa2a8a9fc7ea2ae676bcf62a8aa2a8aa2a741ce731a6e676bcf5a6699a6699a6681a06819e5d399daf3d5d1745d1745d1745d174679705d399daf3d5d1745d1745d1745d1745194450974e676bcf5745d1745d1745d1745d11a5114245574e676bcf5745d1745d1745d1745d11a3b542454e65d399daf3d5d1745d1745d1745d174300ed2f0bd398b95d399daf3d5d1745d1745d1745d174248ed248bd238b922974e676bcf5745d1745d1745d1745d0923b4922f4632e45e17174e676bcf5745d1745d1745d1745d0923b4922f4630c0330c42e5d399daf3d5d1745d1745d1745d174248ed248bd18c020cc3100800,0x3c6f1b99f1b99dafc6e676bcf710e676bcf70eb8b99daf3db8ae0adb99daf3dadab4aca88e676bcf688a2286a1258e676bcf65896258962568ab99daf3d8aa2a8aa2a8aa288ab99daf3d8aa2a8aa2a8a9fc7e9d2e676bcf5d2749d2749d2739ce731a4e676bcf5a4691a4691a4691ce7319e5db99daf3d5d9765d9765d9765d9cc5cd705db99daf3d5d9765d9765d9765d94451d4550976e676bcf5765d9765d9765d976511475154245176e676bcf5765d9765d9765d97651147514e83a4e65db99daf3d5d9765d9765d9765d94451d452f8e9398b95db99daf3d5d9765d9765d9765d94451d452f8e93988d22d76e676bcf5765d9765d9765d97651147514be1785e1845f17176e676bcf5765d9765d9765d97651147514300e4370c0300c02e5db99daf3d5d9765d9765d9765d81051d45008390dc020080200800,0x3c6e6b98db36cdab40d033ccf310c4310c430ec4310c4310b8ae0ad2b4ad2b4ad2b4aca86a1a86a1a86a1a86a1286a1a86a1a86a1a86962568ba2e8ba2e8ba2e8ba2a8aa287f9fe7f9fe7f9fe7f9fe7fa287e9fe7f9fe7f9fe7f9fe7f9fe8a1fa731fe7f9fe7f9fe7f9fe7f9fe691a26819e7f9fe7f9fe7f9fe7f9fe7f9a4689a05c9707f9fe7f9fe7f9fe7f9fe7f94c6894851145509fe7f9fe7f9fe7f9fe7f9fe5311f4714446517451fe7f9fe7f9fe7f9fe7f9fe5311f4714446517450e67f9fe7f9fe7f9fe7f9fe7f94c47cc5510c145d142ecb87f9fe7f9fe7f9fe7f9fe7f94c47cc5248c124d142ecb822dfe7f9fe7f9fe7f9fe7f9fe5311f3149230467450631848b171fe7f9fe7f9fe7f9fe7f9fe5311f1043c0f4670e0631848b1702f7f9fe7f9fe7f9fe7f9fe7f94c47c410f03d19c0d0100422c040bc00,0x3c6f1b99f1b99dafc6e676bcf7c6e676bcf70ff1b99daf3dc3ee1ad399daf3dc3ee1aca86e676bcf70fb8686a125ae676bcf70fb865a9625696b99daf3dc3ee196a588a22880399daf3dc3ee1802007f1fc7e9d2e676bcf70fb85d2749d2741cc731d2e676bcf70fb85d2749d2741a06819e74b99daf3dc3ee1749d2749d05d1745c97051399daf3dc3ee15114451144511445114450944e676bcf70fb854451144511445114451116450ece676bcf70fb84ec3b0ec3b0ec3b0ec3b0ea450e62f399daf3dc3ee12f0bc2f0bc2f0bc2f0bc2f0bc2e8b82f399daf3dc3ee12f0bc2f0bc2f0bc2f0bc2f0bc2388c228bce676bcf70fb84bc2f0bc2f0bc2f0bc2f0bc2f08e2305e170bce676bcf70fb84bc2f0bc2f0bc2f0bc2f0bc2f08e230300c02e2f399daf3dc3ee12f0bc2f0bc2f0bc2f0bc2f0bc2388c0c03000800]

structure GainCert where
  bound : Nat
  charges : Nat
  slopeNum : Nat
  slopeDen : Nat
  cGuard : Nat
  cOwn : Nat
  deriving Inhabited

def gainCerts0 : List (Nat × GainCert) := [(0, ⟨32694266522221356, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(1, ⟨1844017733837160, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(23, ⟨25519936565867828, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(24, ⟨1024804711836668, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(26, ⟨615022993206188, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(46, ⟨9551200462939588, 0x8000000003372d9310efa00000000066e5b2621df80000000000000000000200000002eec0ebe440b780000000ba14a42f87b62000000000d31538938b880000001808521ec685aa000000030e59c17b5301800000000698a9c49c5c1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000000c1dee23c0707e00000003010d2dc9fa40800000000000ba7c4a62dffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c7fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1de27bfbca5080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c177420d5a87180000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c177420d5a87180000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c04290f6342d480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c04290f6342d48000000000000000000000000091669dcfcd7bc80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c04290f6342d4800000000000000000000000009031ecb8a721f800000000000000000000000006021487b1a16a80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d4800000000000000000000000003010a43d8d0b5800000000000000000000000009031ecb8a721f800000000000000000000000006021487b1a16a800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(49, ⟨615022993206188, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003077b88f01c1f80000000c0434b727e902000000000002e9f1298b7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000307789efef29480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000307789efef29480000000000000000000000000307789efef29480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000307789efef29480000000000000000000000000307789efef29480000000000000000000000000307789efef29480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000307789efef29480000000000000000000000000307789efef29480000000000000000000000000307789efef294800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(69, ⟨9551200462939588, 0x8000000003372d9310efa00000000066e5b2621df80000000000000000000200000002eec0ebe440b780000000ba14a42f87b62000000001a62a712717080000001808521ec685aa000000030e59c17b5301800000000698a9c49c5c1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000000c1dee23c0707e00000003010d2dc9fa40800000000000ba7c4a62dffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c7fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1de27bfbca5080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c177420d5a87180000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c1105c5af869280000000000000000000000000c177420d5a87180000000000000000000000000c1105c5af869280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c04290f6342d480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c04290f6342d48000000000000000000000000091669dcfcd7bc80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c0a976a8964b380000000000000000000000000c0a976a8964b380000000000000000000000000c04290f6342d4800000000000000000000000009031ecb8a721f800000000000000000000000006021487b1a16a80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c04290f6342d480000000000000000000000000c04290f6342d4800000000000000000000000003010a43d8d0b5800000000000000000000000009031ecb8a721f800000000000000000000000006021487b1a16a800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(72, ⟨614672577945720, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(92, ⟨9070645716206343, 0x8000000003372d9310efa00000000066e5b2621df80000000000000000000200000006021487b1a16a80000000c0434b727e902000000000d31538938b87fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffa0acb188bcbdf8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffa0acb188bcbdf8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffa045cbd65aa008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffff6fce41e66b76c8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffff6fce41e66b76c8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcf88761010d6c800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x24924924924924924a249289249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000011ec7b6ca8e021800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000011ec7b6ca8e02180000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c042625721949800000000000000000000000011f95822f523df80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c04262572194980000000000000000000000000c04262572194980000000000000000000000001b0953a4cbd9bc80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000c04262572194980000000000000000000000000c04262572194980000000000000000000000000c042625721949800000000000000000000000018084c4ae43292800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009098d26b093fe800000000000000000000000009098d26b093fe800000000000000000000000009098d26b093fe800000000000000000000000009098d26b093fe800000000000000000000000000000000000000800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(115, ⟨5730860443867940, 0x8000000003372d9310efa00000000066e5b2621df80000000000000000000200000002eec0ebe440b780000000ba14a42f87b62000000000d31538938b8800000017429485f0f6c200000002f583e4475790800000000698a9c49c5c1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003077b88f01c1f80000000c0434b727e902000000000002e9f1298b80000001770b9abfb8182000000030e59c17b5301800000000353df68a093200000005e97afeb0392180000000c396705ed4c06000000000d4f7da2824c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcf88761010d6c7fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcf88761010d6c7fffffffcf88761010d6c7fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcf88761010d6c8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000090ffb81d6b5dd8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000090ffb81d6b5dd8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000090ffb81d6b5dd8000000000000000000000000091cd83822f99b8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000090ffb81d6b5dd8000000000000000000000000091cd83822f99b8000000000000000000000000091669dcfcd7bc8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000090ffb81d6b5dd8000000000000000000000000091cd83822f99b8000000000000000000000000091669dcfcd7bc8000000000000000000000000090ffb81d6b5dd800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009098d26b093fe800000000000000000000000009098d26b093fe800000000000000000000000009098d26b093fe800000000000000000000000009098d26b093fe800000000000000000000000000000000000000800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009098d26b093fe800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009098d26b093fe8000000000000000000000000091669dcfcd7bc800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009098d26b093fe8000000000000000000000000091669dcfcd7bc8000000000000000000000000090ffb81d6b5dd800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009098d26b093fe800000000000000000000000009031ecb8a721f800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000009031ecb8a721f800000000000000000000000009031ecb8a721f800000000000000000000000006021487b1a16a800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(118, ⟨205241274575708, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000000c1dee23c0707e00000003010d2dc9fa40800000000000ba7c4a62e00000005dc2e6afee06080000000c396705ed4c06000000000d4f7da2824c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000005cedeed5c5e14800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000005cedeed5c5e14800000000000000000000000005cedeed5c5e14800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(138, ⟨5563035449197815, 0x80000000b863e616c1ffe00000002db213d34e62080000000000000000000200000005d0a5217c3db080000000bd60f911d5e42000000001a62a71271707fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000001770b9abfb8182000000030e59c17b5301800000000353df68a093200000005e97afeb0392180000000c396705ed4c06000000000d4f7da2824c, 0x8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000007fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcf88761010d6c7fffffffa23d47ef2492b8000000000000000000007fffffffcfef5bc272f4b7fffffffa23d47ef2492b7fffffffa23d47ef2492b8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008e3a4200ca969800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008ea127b32cb48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008ea127b32cb4880000000000000000000000000bb857021b6daa800000000000000000000000000000000000000800000000000000000000000008dd35c4e6878a80000000000000000000000000bb857021b6daa800000000000000000000000008dd35c4e6878a800000000000000000000000000000000000000800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008d6578c5b50a8800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008cfe931352ec9800000000000000000000000008dd35c4e6878a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006021487b1a16a800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(141, ⟨204890859315240, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000005dc2e6afee06080000000c396705ed4c06000000000d4f7da2824c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(161, ⟨5563035449197815, 0x80000000b863e616c1ffe00000002db213d34e620800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000001770b9abfb8182000000030e59c17b5301800000000698a9c49c5c200000005dc2e6afee06080000000c396705ed4c06000000001a62a7127170, 0x8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000007fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcf88761010d6c7fffffffa23d47ef2492b8000000000000000000007fffffffcfef5bc272f4b7fffffffa23d47ef2492b7fffffffa23d47ef2492b8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008e3a4200ca969800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008ea127b32cb48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008ea127b32cb4880000000000000000000000000bb857021b6daa800000000000000000000000000000000000000800000000000000000000000008dd35c4e6878a80000000000000000000000000bb857021b6daa800000000000000000000000008dd35c4e6878a800000000000000000000000000000000000000800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008d6578c5b50a8800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000008cfe931352ec9800000000000000000000000008dd35c4e6878a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006021487b1a16a8000000000000000000000000030e1d6d48bfd98000000000000000000000000000000000000008000000000000000000000000000d13296fef248000000000000000000000000000d13296fef248000000000000000000000000000d13296fef24800000000000000000000000000000000000000⟩),
(163, ⟨219266810056524, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000005dc2e6afee06080000000c396705ed4c06000000001a62a7127170, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b58000000000000000000000000000000000000008000000000000000000000000000d13296fef24800000000000000000000000000000000000000⟩),
(184, ⟨2763159999906584, 0x8000000003372d9310efa00000000066e5b2621df80000000000000000000200000002eec0ebe440b780000000ba14a42f87b62000000000d31538938b87fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000000c1dee23c0707e00000003010d2dc9fa40800000000000ba7c4a62e00000005dc2e6afee06080000000c396705ed4c06000000001a62a7127170, 0x8000000000000000000008000000000000000000008000000000000000000007fffffffcfef5bc272f4b8000000000000000000008000000000000000000008000000000000000000007fffffffcf88761010d6c8000000000000000000008000000000000000000007fffffffcf88761010d6c7fffffffcf88761010d6c8000000000000000000007fffffffcfef5bc272f4b7fffffffcf88761010d6c7fffffffcf88761010d6c8000000000000000000007fffffffcfef5bc272f4b7fffffffcfef5bc272f4b8000000000000000000007fffffffff2ecd69010dc7fffffffff2ecd69010dc800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000060ef13dfde528800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006155f99240707800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006155f992407078000000000000000000000000060ef13dfde5288000000000000000000000000000000000000008000000000000000000000000060882e2d7c3498000000000000000000000000060ef13dfde5288000000000000000000000000060882e2d7c349800000000000000000000000000000000000000800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000060ef13dfde5288000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000060882e2d7c3498000000000000000000000000060882e2d7c349800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006021487b1a16a800000000000000000000000003010a43d8d0b58000000000000000000000000000000000000008000000000000000000000000000d13296fef248000000000000000000000000000d13296fef248000000000000000000000000000d13296fef24800000000000000000000000000000000000000⟩),
(186, ⟨175207630234, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003077b88f01c1f80000000c0434b727e902000000000002e9f1298b, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(189, ⟨16112343195, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000000078b1eaa82b80000000000f737b7a36e000000000002e9f1298b, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000003dbd6f518b8000000000000000000000000000000000000008000000000000000000000000000002d972923b800000000000000000000000000000000000000⟩),
(207, ⟨2616548141421192, 0x80000000b863e616c1ffe00000002db213d34e620800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000005dc2e6afee06080000000c396705ed4c06000000001a62a7127170, 0x8000000000000000000007fffffffcf88761010d6c8000000000000000000007fffffffa23d47ef2492b7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000005e299dc33d8b4800000000000000000000000000000000000000800000000000000000000000005dc2b810db6d5800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b58000000000000000000000000000000000000008000000000000000000000000000d13296fef24800000000000000000000000000000000000000⟩),
(230, ⟨852814782740526, 0x8000000003372d9310efa00000000066e5b2621df800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003077b88f01c1f80000000c0434b727e902000000000d31538938b8, 0x8000000000000000000007fffffffcf88761010d6c8000000000000000000007fffffffcf88761010d6c7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000030de6fa25147380000000000000000000000000000000000000080000000000000000000000000307789efef294800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b58000000000000000000000000000000000000008000000000000000000000000000d2e69980f2d800000000000000000000000000000000000000⟩),
(253, ⟨852814782740526, 0x8000000003372d9310efa00000000066e5b2621df800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003077b88f01c1f80000000c0434b727e90200000000214dbdcd36ea, 0x8000000000000000000007fffffffcf88761010d6c8000000000000000000007fffffffcf88761010d6c7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000030de6fa25147380000000000000000000000000000000000000080000000000000000000000000307789efef294800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000214ad3dc0d5f800000000000000000000000000000000000000⟩),
(276, ⟨852814782740526, 0x8000000003372d9310efa00000000066e5b2621df800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003077b88f01c1f80000000c0434b727e902000000001a60a687b5ba, 0x8000000000000000000007fffffffcf88761010d6c8000000000000000000007fffffffcf88761010d6c7fffffffcfef5bc272f4b800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000030de6fa25147380000000000000000000000000000000000000080000000000000000000000000307789efef294800000000000000000000000003010a43d8d0b5800000000000000000000000003010a43d8d0b5800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003010a43d8d0b58000000000000000000000000000000000000008000000000000000000000000001a5dbc968c2f800000000000000000000000000000000000000⟩),
(277, ⟨762673529936, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000000b4562190ca80000000001e5c89345ea00000000003e8e28122a, 0x8000000000000000000007ffffffffff8a380681608000000000000000000007ffffffffff8a380681607ffffffffffc51c0340b0800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000000000b0abf63df08000000000000000000000000000000000000008000000000000000000000000000075c7f97ea0800000000000000000000000000003ae3fcbf50800000000000000000000000000003ae3fcbf50800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000007961a63a2a800000000000000000000000000000000000000800000000000000000000000000003e7da97ada800000000000000000000000000000000000000⟩),
(299, ⟨845574744043265, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000003010be5c3fc9680000000c0344071cf51a000000000d305343dadd, 0x8000000000000000000007fffffffcfef530ac575f8000000000000000000007fffffffcfef530ac575f7fffffffcff3014a916af800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000030145b35067f1800000000000000000000000000000000000000800000000000000000000000003010acf53a8a180000000000000000000000000300cfeb56e95180000000000000000000000000300cfeb56e951800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000300d0f148a5f68000000000000000000000000000000000000008000000000000000000000000000d3042c5438d800000000000000000000000000000000000000⟩),
(300, ⟨15695522252789, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000000e46958b558a800000000382ec63a58ea000000000d305343dadd, 0x8000000000000000000007fffffffff1ba80e4fe6b8000000000000000000007fffffffff1ba80e4fe6b7fffffffff1f564e1bdbb800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000000e806317c0e58000000000000000000000000000000000000008000000000000000000000000000e457f1b01958000000000000000000000000000e0a9b1e42458000000000000000000000000000e0a9b1e4245800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000e0ba10ffeea8000000000000000000000000000000000000008000000000000000000000000000d3042c5438d800000000000000000000000000000000000000⟩),
(322, ⟨845324151031709, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000300d08750588d80000000c02568d4e64f6000000001a5ea5fcfa04, 0x8000000000000000000007fffffffcff2f892e3ec38000000000000000000007fffffffcff2f892e3ec37fffffffcff6a6d2afe13800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000003010b5ace808d80000000000000000000000000000000000000080000000000000000000000000300d076d1c13d800000000000000000000000003009592d501ed800000000000000000000000003009592d501ed800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003009592d501ed8000000000000000000000000000000000000008000000000000000000000000001a5e957e62b4800000000000000000000000000000000000000⟩),
(345, ⟨845324151031709, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000300d08750588d80000000c02568d4e64f6000000000d2f52fe7d02, 0x8000000000000000000007fffffffcff2f892e3ec38000000000000000000007fffffffcff2f892e3ec37fffffffcff6a6d2afe13800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000003010b5ace808d80000000000000000000000000000000000000080000000000000000000000000300d076d1c13d800000000000000000000000003009592d501ed800000000000000000000000003009592d501ed800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003009592d501ed8000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(346, ⟨30881304070891, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000001c1546bb1bdb8000000006f698af9722e000000000d2f52fe7d02, 0x8000000000000000000007ffffffffe3eac9c37b758000000000000000000007ffffffffe3eac9c37b757ffffffffe425adc03ac5800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000001c501a3943db8000000000000000000000000000000000000008000000000000000000000000001c15363c848b8000000000000000000000000001bda523fc53b8000000000000000000000000001bda523fc53b800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000001bda523fc53b8000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(368, ⟨845073558020153, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000300962ece712980000000c016d2b46c766000000000d2f52fe7d02, 0x8000000000000000000007fffffffcff69e1b026278000000000000000000007fffffffcff69e1b026277fffffffcffa4c5ace577800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000000300d1024c992980000000000000000000000000000000000000080000000000000000000000000300961e4fd9d9800000000000000000000000003005b3a531a89800000000000000000000000003005b3a531a89800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003005b3a531a898000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(369, ⟨30881304070891, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000001c1546bb1bdb8000000006f698af9722e000000000d2f52fe7d02, 0x8000000000000000000007ffffffffe3eac9c37b758000000000000000000007ffffffffe3eac9c37b757ffffffffe425adc03ac5800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000001c501a3943db8000000000000000000000000000000000000008000000000000000000000000001c15363c848b8000000000000000000000000001bda523fc53b8000000000000000000000000001bda523fc53b800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000001bda523fc53b8000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(391, ⟨785166268855241, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000002ca19ee1dc4b980000000b277c288415a6000000000d2f52fe7d02, 0x8000000000000000000007fffffffd35e62260d2978000000000000000000007fffffffd35e62260d2977fffffffd3621065d91e7800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000002ca54c19becb9800000000000000000000000000000000000000800000000000000000000000002ca19dd9f2d69800000000000000000000000002c9def9a26e19800000000000000000000000002c9def9a26e19800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000002c9def9a26e198000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(392, ⟨30881304070891, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000001c1546bb1bdb8000000006f698af9722e000000000d2f52fe7d02, 0x8000000000000000000007ffffffffe3eac9c37b758000000000000000000007ffffffffe3eac9c37b757ffffffffe425adc03ac5800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000001c501a3943db8000000000000000000000000000000000000008000000000000000000000000001c15363c848b8000000000000000000000000001bda523fc53b8000000000000000000000000001bda523fc53b800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000001bda523fc53b8000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(414, ⟨784665082832128, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000002c9a53d19f5f080000000b25a96474da82000000000d2f52fe7d02, 0x8000000000000000000007fffffffd365ad364a1608000000000000000000007fffffffd365ad364a1607fffffffd3695b76160b0800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000002c9e010981df0800000000000000000000000000000000000000800000000000000000000000002c9a52c9b5ea0800000000000000000000000002c96a489e9f50800000000000000000000000002c96a489e9f50800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000002c96a489e9f508000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(437, ⟨784665082832128, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000002c9a53d19f5f080000000b25a96474da82000000000d2f52fe7d02, 0x8000000000000000000007fffffffd365ad364a1608000000000000000000007fffffffd365ad364a1607fffffffd3695b76160b0800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000002c9e010981df0800000000000000000000000000000000000000800000000000000000000000002c9a52c9b5ea0800000000000000000000000002c96a489e9f50800000000000000000000000002c96a489e9f50800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000002c96a489e9f508000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(460, ⟨784665082832128, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000002c9a53d19f5f080000000b25a96474da82000000000d2f52fe7d02, 0x8000000000000000000007fffffffd365ad364a1608000000000000000000007fffffffd365ad364a1607fffffffd3695b76160b0800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000002c9e010981df0800000000000000000000000000000000000000800000000000000000000000002c9a52c9b5ea0800000000000000000000000002c96a489e9f50800000000000000000000000002c96a489e9f50800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000002c96a489e9f508000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩),
(483, ⟨784665082832128, 0x80000000001d71fe5fa8200000000003ae3fcbf50800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000002c9a53d19f5f080000000b25a96474da82000000000d2f52fe7d02, 0x8000000000000000000007fffffffd365ad364a1608000000000000000000007fffffffd365ad364a1607fffffffd3695b76160b0800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000002c9e010981df0800000000000000000000000000000000000000800000000000000000000000002c9a52c9b5ea0800000000000000000000000002c96a489e9f50800000000000000000000000002c96a489e9f50800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000002c96a489e9f508000000000000000000000000000000000000008000000000000000000000000000d2f427fe5b2800000000000000000000000000000000000000⟩)]

def lossCerts0 : List (Nat × Nat) := [(0, 45728036750827702), (2, 1691137059430762), (46, 45742671812207362), (48, 1691137059430762), (49, 14142090789822), (51, 810956806096895), (92, 49330369596865348), (94, 49325519527306561), (99, 14142090789822), (138, 49339000160003235), (142, 44094946966325742), (146, 810956806096895), (185, 45786576996346342), (188, 44906396743012475), (189, 1607771521403968), (192, 810956806096895), (230, 49345004658245008), (237, 14142090789822), (277, 45895901872736652), (282, 899984482615617), (322, 47620453265490830), (324, 44109582027705402), (326, 3525013328575250), (368, 49359639719624668), (372, 14142090789822), (414, 47635088326870490), (416, 44124217089085062), (422, 23200436953590), (460, 49374274781004328), (462, 49289263949597872), (464, 46943707348869174), (506, 52073498812647730), (508, 51837343553639757), (552, 52135851915263692), (554, 412123264602548), (598, 153682543415575786), (600, 16706819829405533), (602, 11750382295602140), (644, 310893398321298904), (646, 297504527639646022), (648, 32898427726860204), (690, 314850405640750320), (692, 48840670982953730), (736, 513898396791775360), (738, 72888230270466668), (782, 1309295899972944996), (784, 115166204440655260), (829, 0), (875, 0), (921, 0), (966, 2234262541146450124)]

def gainCerts1 : List (Nat × GainCert) := [(0, ⟨2892976000702619380, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(1, ⟨107454662625306276, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(23, ⟨1455906412443535304, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(24, ⟨83575848708571548, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(25, ⟨59718389650675028, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a114200000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(27, ⟨35860930592778508, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a1142000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450800000558c58d64df9aba000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(46, ⟨1091268809924040588, 0x800000536386cc7c101b2000000a6c70d98f82036800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87fffffea9cf4e39aa9da28000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87fffffea9cf4e39aa9da28000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87fffffea9cf4e39aa9da27fffffea9cf4e39aa9da28000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87fffffea9cf4e39aa9da28000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c800000000000000000000000558c2c71955897880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c8000000000000000000000004b1fbb9805d694280000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c80000000000000000000000040b34abe765490c8000000000000000000000004b1fbb9805d694280000000000000000000000040b34abe765490c8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000002bda690b57508a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000002bda690b57508a080000000000000000000000040292155300271a8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000003646d9e4e6d28d68000000000000000000000003646d9e4e6d28d68000000000000000000000002bda690b57508a080000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000000af69a42d5d422880000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(47, ⟨557582370106743788, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a114200000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c381dc689e4f708000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a0800000000000000000000000212a1654e76bb948000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a080000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000000af69a42d5d422880000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(69, ⟨776023023676738728, 0x80000000bb69766528da20000000176d2ecca51b48000000000000000000020000014d8e1b31f0406c8000002a720653ce03cde00000003010bb63fef017fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a114200000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c7fffffeb5603c3a86e74c8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c7fffffeb5603c3a86e74c7ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c7fffffeb5603c3a86e74c7ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c7fffffeb5603c3a86e74c7ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87fffffe0308f2339501bc8000000000000000000008000000000000000000008000000000000000000007fffffeb5603c3a86e74c7ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247fffffe0308f2339501bc8000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x24924924924924924924924924924924924a24924a249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000052d6cb4ef79063880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000052d6cb4ef79063880000000000000000000000035bca562725829480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000052d6cb4ef79063880000000000000000000000035bca562725829480000000000000000000000035eb7fc00ba25fc80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000052d6cb4ef79063880000000000000000000000035bca562725829480000000000000000000000035bca5627258294800000000000000000000000755b871bffb7f1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000052d6cb4ef79063880000000000000000000000035bca562725829480000000000000000000000035bca562725829480000000000000000000000035d412913efd4488000000000000000000000006b794ac4e4b05288000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000490bfc26a92ddf8800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000490bfc26a92ddf8800000000000000000000000490bfc26a92ddf8800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000490bfc26a92ddf8800000000000000000000000490bfc26a92ddf88000000000000000000000002bf1d63a23f5a54800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000490bfc26a92ddf8800000000000000000000000490bfc26a92ddf88000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000490bfc26a92ddf88000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a0800000000000000000000000212a1654e76bb948000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a080000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000000af69a42d5d422880000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(92, ⟨557582370106743788, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000002000000ab3eec3c0260eb8000002a720653ce03cde00000003010bb63fef0180000054e40ca79c079ba000000acc9250577fe38800000018085db1ff7809ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a11420000015631635937e6ae8000002c9c5165e31e95a0000000307a16a2f382e800000564e14cc2126a32000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c381dc689e4f708000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a0800000000000000000000000212a1654e76bb948000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a080000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000000af69a42d5d422880000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(95, ⟨35839575733940300, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450800000558c58d64df9aba000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e80000000000000000000000015630b1c655625e8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(115, ⟨533724911048847268, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002acfbb0f00983ae000000a9c8194f380f3780000000c042ed8ffbc060000015390329e701e6e8000002b3249415dff8e20000000602176c7fde027fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000c042ed8ffbc06000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450800000558c58d64df9aba000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007ffffff5396b5f60028897ffffff5396b5f60028897ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c381dc689e4f708000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a0800000000000000000000000215a1bf71d426458000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a08000000000000000000000002113d46ab753129800000000000000000000000161d3a27e17ef018000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000000af69a42d5d42288000000000000000000000002083c38415cf11680000000000000000000000015bd2ee375d199f8000000000000000000000000b269fe50baacd9800000000000000000000000000000000000000800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000000000000000000⟩),
(117, ⟨328913713696722618, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000ab3eec3c0260eb8000002a720653ce03cde00000003010bb63fef0180000054e40ca79c079ba000000acc9250577fe38800000018085db1ff7809ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450800000558c58d64df9aba000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247fffffea9cf4e39aa9da28000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87fffffea9cf4e39aa9da28000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020a118303da60eb80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020a118303da60eb80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020a118303da60eb80000000000000000000000020a118303da60eb80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020a118303da60eb80000000000000000000000020a118303da60eb80000000000000000000000020b8855f0a4b29f80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020a118303da60eb80000000000000000000000020a118303da60eb80000000000000000000000020b8855f0a4b29f8000000000000000000000002af61bdb0082f6d8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002089ab017100f378000000000000000000000002089ab017100f378000000000000000000000002089ab017100f378000000000000000000000002089ab017100f37800000000000000000000000000000000000000800000000000000000000000161d3a27e17ef01800000000000000000000000161d3a27e17ef01800000000000000000000000161d3a27e17ef01800000000000000000000000161d3a27e17ef01800000000000000000000000161d3a27e17ef01800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000020fb3bf74e2182c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000020fb3bf74e2182c8000000000000000000000002112a9261ac69e080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba845080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020e3cec8817c67880000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(138, ⟨533724911048847268, 0x80000000bb69766528da20000000176d2ecca51b480000000000000000000200000008ef489510b2a280000001de1d6a11983ba0000000601a2bb7c0f3a8000002acfbb0f00983ae000000a9c8194f380f3780000000c042ed8ffbc060000015390329e701e6e8000002b3249415dff8e20000000602176c7fde027fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000c042ed8ffbc06000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450800000558c58d64df9aba000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007ffffff5396b5f60028897ffffff5396b5f60028897ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c381dc689e4f708000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c094368f09ac088000000000000000000000002c20b097bd3fdbc8000000000000000000000002c094368f09ac088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a0800000000000000000000000215a1bf71d426458000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bf1d63a23f5a548000000000000000000000002bf1d63a23f5a548000000000000000000000002bda690b57508a08000000000000000000000002113d46ab753129800000000000000000000000161d3a27e17ef018000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002bda690b57508a08000000000000000000000002bda690b57508a08000000000000000000000000af69a42d5d42288000000000000000000000002083c38415cf11680000000000000000000000015bd2ee375d199f8000000000000000000000000b269fe50baacd9800000000000000000000000000000000000000800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000003005a235d6ab1800000000000000000000000000000000000000⟩),
(161, ⟨334557964007581556, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000002000000ab3eec3c0260eb8000002a720653ce03cde00000003010bb63fef0180000054e40ca79c079ba000000acc9250577fe38800000018085db1ff7809ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450800000558c58d64df9aba000000b27145978c7a5680000000c1e85a8bce0ba00000159385330849a8c8000002c9c5165e31e95a0000000307a16a2f382e, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd87ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002112a9261ac69e08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002112a9261ac69e08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002112a9261ac69e080000000000000000000000021418383b410d488000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002112a9261ac69e080000000000000000000000021418383b410d48800000000000000000000000212a1654e76bb948000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000002112a9261ac69e080000000000000000000000021418383b410d48800000000000000000000000212a1654e76bb948000000000000000000000002112a9261ac69e080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000020fb3bf74e2182c80000000000000000000000020fb3bf74e2182c80000000000000000000000020fb3bf74e2182c80000000000000000000000000000000000000080000000000000000000000020e3cec8817c67880000000000000000000000020e3cec8817c67880000000000000000000000020e3cec8817c67880000000000000000000000020e3cec8817c67880000000000000000000000020e3cec8817c678800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c800000000000000000000000212a1654e76bb9480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c800000000000000000000000212a1654e76bb948000000000000000000000002112a9261ac69e080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020fb3bf74e2182c80000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba845080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000020e3cec8817c67880000000000000000000000020e3cec8817c67880000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(162, ⟨11960761817205572, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a11420000015631635937e6ae8000002c9c5165e31e95a0000000307a16a2f382e, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015329c1ef08ae8080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015329c1ef08ae8080000000000000000000000015329c1ef08ae808000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(164, ⟨11939406958367364, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000015631635937e6ae8000002c9c5165e31e95a0000000307a16a2f382e, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(184, ⟨161319955954026200, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000002000000ab3eec3c0260eb8000002a720653ce03cde00000003010bb63fef017fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a11420000015631635937e6ae8000002c9c5165e31e95a0000000602176c7fde02, 0x8000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000007ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007fffffffd0589fdaf5a2c7fffffffd0589fdaf5a2c800000000000000000000800000000000000000000, 0x249249249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000161c0ee344f27b880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000016337c12119796c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000016337c12119796c800000000000000000000000161c0ee344f27b88000000000000000000000000000000000000008000000000000000000000001604a1b4784d604800000000000000000000000161c0ee344f27b88000000000000000000000001604a1b4784d60480000000000000000000000000000000000000080000000000000000000000015ed3485aba845080000000000000000000000015ed3485aba845080000000000000000000000015ed3485aba8450800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000161c0ee344f27b88000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000001604a1b4784d6048000000000000000000000001604a1b4784d60480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000002fa760250a5d4800000000000000000000000002fa760250a5d4800000000000000000000000002fa760250a5d4800000000000000000000000000000000000000⟩),
(187, ⟨10677429419104, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(207, ⟨161319955954026200, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000002000000ab3eec3c0260eb8000002a720653ce03cde0000000601a2bb7c0f3a7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff8000002c384a2b42860b2000000af6a55c03fc67880000000002c64b8a11420000015631635937e6ae8000002c9c5165e31e95a0000000602176c7fde02, 0x8000000000000000000008000000000000000000008000000000000000000007ffffff50965bd2a2bdd88000000000000000000008000000000000000000008000000000000000000007ffffff4f1f88e5d86c248000000000000000000008000000000000000000007ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff4f1f88e5d86c247ffffff4f1f88e5d86c248000000000000000000007ffffff50965bd2a2bdd87ffffff50965bd2a2bdd88000000000000000000007fffffffd0589fdaf5a2c7fffffffd0589fdaf5a2c800000000000000000000800000000000000000000, 0x249249249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000161c0ee344f27b880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000016337c12119796c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000016337c12119796c800000000000000000000000161c0ee344f27b88000000000000000000000000000000000000008000000000000000000000001604a1b4784d604800000000000000000000000161c0ee344f27b88000000000000000000000001604a1b4784d60480000000000000000000000000000000000000080000000000000000000000015ed3485aba845080000000000000000000000015ed3485aba845080000000000000000000000015ed3485aba8450800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000161c0ee344f27b88000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000001604a1b4784d6048000000000000000000000001604a1b4784d60480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000015ed3485aba84508000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000002fa760250a5d4800000000000000000000000002fa760250a5d4800000000000000000000000002fa760250a5d4800000000000000000000000000000000000000⟩),
(210, ⟨10677429419104, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e20000000000b192e28450, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(211, ⟨972133991471, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000001a6aff7b0bcc800000000363924bb203a0000000000b192e28450, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000d8a88cfef7380000000000000000000000000000000000000080000000000000000000000000000add283abb5800000000000000000000000000000000000000⟩),
(230, ⟨152770529004974886, 0x8000002a0f7821709c7aa000000a6c70d98f82036800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000015631635937e6ae8000002c9c5165e31e95a0000000602176c7fde02, 0x8000000000000000000007ffffff4f1f88e5d86c248000000000000000000007fffffea9cf4e39aa9da27ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000157a784b31fb41280000000000000000000000000000000000000080000000000000000000000015630b1c655625e8000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000002fa760250a5d4800000000000000000000000000000000000000⟩),
(253, ⟨49797075475025980, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e200000003010bb63fef01, 0x8000000000000000000007ffffff4f1f88e5d86c248000000000000000000007ffffff4f1f88e5d86c247ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000b2574a06f1e5908000000000000000000000000000000000000008000000000000000000000000b0e0771a2793dc8000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000003005a235d6ab1800000000000000000000000000000000000000⟩),
(276, ⟨49797075475025980, 0x80000000bb69766528da20000000176d2ecca51b4800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000b0e128ad0a182c8000002bda95700ff19e20000000601a2bb7c0f3a, 0x8000000000000000000007ffffff4f1f88e5d86c248000000000000000000007ffffff4f1f88e5d86c247ffffff50965bd2a2bdd8800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000b2574a06f1e5908000000000000000000000000000000000000008000000000000000000000000b0e0771a2793dc8000000000000000000000000af69a42d5d42288000000000000000000000000af69a42d5d4228800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af69a42d5d422880000000000000000000000000000000000000080000000000000000000000000600f128998aea800000000000000000000000000000000000000⟩),
(277, ⟨42651845174196, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000027ffd29fcf718000000006c8c714e2ece000000000e46660747f5, 0x8000000000000000000007ffffffffe646936778848000000000000000000007ffffffffe646936778847fffffffff32349b3bc42800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000000269622e4cb3a80000000000000000000000000000000000000080000000000000000000000000019b96c98877c8000000000000000000000000000cdcb64c43be8000000000000000000000000000cdcb64c43be800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000001b1f5bf4b3188000000000000000000000000000000000000008000000000000000000000000000e42a5a86f5a800000000000000000000000000000000000000⟩),
(299, ⟨49374007383219220, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000af69e2f8e987ea8000002bd74190a7510b20000000300d15dbe079d, 0x8000000000000000000007ffffff5096ce99f8fc668000000000000000000007ffffff5096ce99f8fc667ffffff50a3ab50454024800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000af760e1c5347588000000000000000000000000000000000000008000000000000000000000000af69316607039a8000000000000000000000000af5c54afbabfdc8000000000000000000000000af5c54afbabfdc800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af5d02823e6b9180000000000000000000000000000000000000080000000000000000000000000300cd9d5f2f02800000000000000000000000000000000000000⟩),
(300, ⟨914352146210169, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000340164092894f80000000ccce629191646000000001c161d28caeb, 0x8000000000000000000007fffffffcc09b524ffb018000000000000000000007fffffffcc09b524ffb017fffffffccd78089c3ebf800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000034c4163fc48bd8000000000000000000000000000000000000008000000000000000000000000033f64adb004ff8000000000000000000000000033287f763c1418000000000000000000000000033287f763c141800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000033335c9e76cf68000000000000000000000000000000000000008000000000000000000000000001c125cc9f250800000000000000000000000000000000000000⟩),
(301, ⟨825324469691447, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000002ef1de189d00d80000000b8904acf6313e000000001c161d28caeb, 0x8000000000000000000007fffffffd1193b158b4438000000000000000000007fffffffd1193b158b4437fffffffd1e7067a4f801800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000002fb4904f38f7b800000000000000000000000000000000000000800000000000000000000000002ee6c4ea74bbd800000000000000000000000002e18f985b07ff800000000000000000000000002e18f985b07ff800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000002e23d6adeb3b48000000000000000000000000000000000000008000000000000000000000000001c125cc9f250800000000000000000000000000000000000000⟩),
(322, ⟨49359372321839560, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000af5be5a8c359e98000002bd3c23c9dc58ae000000030097053c2039, 0x8000000000000000000007ffffff50a41e179b7eb28000000000000000000007ffffff50a41e179b7eb27ffffff50b0facde7c270800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000af68be9eb0c50c8000000000000000000000000000000000000008000000000000000000000000af5be1e864814e8000000000000000000000000af4f0532183d908000000000000000000000000af4f0532183d90800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af4f0532183d90800000000000000000000000000000000000000800000000000000000000000003009344dd479e800000000000000000000000000000000000000⟩),
(323, ⟨1622139184998520, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000005c322f114e899800000016d918eb22936e000000030097053c2039, 0x8000000000000000000007fffffffa3ce0cf49f0028000000000000000000007fffffffa3ce0cf49f0027fffffffa49bd859633c0800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000005cffbe70253bc800000000000000000000000000000000000000800000000000000000000000005c31f30b60ffe800000000000000000000000005b6427a69cc40800000000000000000000000005b6427a69cc40800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000005b6427a69cc40800000000000000000000000000000000000000800000000000000000000000003009344dd479e800000000000000000000000000000000000000⟩),
(345, ⟨49344737260459900, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000af4e962b20d79d8000002bd06e5d3524f7e0000000594358916e792, 0x8000000000000000000007ffffff50b16d953e00fe8000000000000000000007ffffff50b16d953e00fe7ffffff50be4a4b8a44bc800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000af5b6f210e42c08000000000000000000000000000000000000008000000000000000000000000af4e926ac1ff028000000000000000000000000af41b5b475bb448000000000000000000000000af41b5b475bb44800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af41b5b475bb448000000000000000000000000000000000000008000000000000000000000000059431c8b80ef7800000000000000000000000000000000000000⟩),
(368, ⟨49344737260459900, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000af4e962b20d79d8000002bd06e5d3524f7e00000002ca1ac48b73c9, 0x8000000000000000000007ffffff50b16d953e00fe8000000000000000000007ffffff50b16d953e00fe7ffffff50be4a4b8a44bc800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000af5b6f210e42c08000000000000000000000000000000000000008000000000000000000000000af4e926ac1ff028000000000000000000000000af41b5b475bb448000000000000000000000000af41b5b475bb44800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000af41b5b475bb44800000000000000000000000000000000000000800000000000000000000000002ca17042c9b2e800000000000000000000000000000000000000⟩),
(369, ⟨1705504723025314, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000060ef4fe5cbdc380000001808612041e816000000001c161d28caeb, 0x8000000000000000000007fffffff9f10ec2021ad88000000000000000000007fffffff9f10ec2021ad87fffffff9fdeb784e5e96800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000061bcdf44a28e68000000000000000000000000000000000000008000000000000000000000000060ef13dfde528800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006021487b1a16a8000000000000000000000000000000000000008000000000000000000000000001c125cc9f250800000000000000000000000000000000000000⟩),
(391, ⟨45757039475801914, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000a28f982f1cbf5b80000028a0aede341ee7600000002c9a61387a500, 0x8000000000000000000007ffffff5d706b914219408000000000000000000007ffffff5d706b914219407ffffff5d7d48478e5cfe800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000a29c71250a2a7e8000000000000000000000000000000000000008000000000000000000000000a28f946ebde6c08000000000000000000000000a282b7b871a3028000000000000000000000000a282b7b871a302800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000a282b7b871a302800000000000000000000000000000000000000800000000000000000000000002c9a25328cc65800000000000000000000000000000000000000⟩),
(392, ⟨1705504723025314, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000060ef4fe5cbdc380000001808612041e81600000002c9a61387a500, 0x8000000000000000000007fffffff9f10ec2021ad88000000000000000000007fffffff9f10ec2021ad87fffffff9fdeb784e5e96800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000061bcdf44a28e68000000000000000000000000000000000000008000000000000000000000000060ef13dfde528800000000000000000000000006021487b1a16a800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000006021487b1a16a800000000000000000000000000000000000000800000000000000000000000002c9a25328cc65800000000000000000000000000000000000000⟩),
(414, ⟨45742404414422254, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000a28248b17a3d0f800000289d5afecb7e54600000002c9a61387a500, 0x8000000000000000000007ffffff5d7dbb0ee49b8c8000000000000000000007ffffff5d7dbb0ee49b8c7ffffff5d8a97c530df4a800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000a28f21a767a8328000000000000000000000000000000000000008000000000000000000000000a28244f11b64748000000000000000000000000a275683acf20b68000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000002c9a25328cc65800000000000000000000000000000000000000⟩),
(437, ⟨45742404414422254, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000a28248b17a3d0f800000289d5afecb7e54600000002c9a61387a500, 0x8000000000000000000007ffffff5d7dbb0ee49b8c8000000000000000000007ffffff5d7dbb0ee49b8c7ffffff5d8a97c530df4a800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000a28f21a767a8328000000000000000000000000000000000000008000000000000000000000000a28244f11b64748000000000000000000000000a275683acf20b68000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000002c9a25328cc65800000000000000000000000000000000000000⟩),
(460, ⟨45742404414422254, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000a28248b17a3d0f800000289d5afecb7e54600000002c9a61387a500, 0x8000000000000000000007ffffff5d7dbb0ee49b8c8000000000000000000007ffffff5d7dbb0ee49b8c7ffffff5d8a97c530df4a800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000a28f21a767a8328000000000000000000000000000000000000008000000000000000000000000a28244f11b64748000000000000000000000000a275683acf20b68000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000002c9a25328cc65800000000000000000000000000000000000000⟩),
(483, ⟨45742404414422254, 0x80000000066e5b2621df2000000000cdcb64c43be800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000a28248b17a3d0f800000289d5afecb7e54600000002c9a61387a500, 0x8000000000000000000007ffffff5d7dbb0ee49b8c8000000000000000000007ffffff5d7dbb0ee49b8c7ffffff5d8a97c530df4a800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000a28f21a767a8328000000000000000000000000000000000000008000000000000000000000000a28244f11b64748000000000000000000000000a275683acf20b68000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000a275683acf20b6800000000000000000000000000000000000000800000000000000000000000002c9a25328cc65800000000000000000000000000000000000000⟩)]

def lossCerts1 : List (Nat × Nat) := [(0, 2668561049326057142), (2, 103674687107279514), (16, 52249466818242305), (46, 2671244199879510644), (48, 104271703830527384), (55, 824246529205096), (57, 824246529205096), (92, 2672097014662251170), (94, 2568649557360928882), (95, 104271703830527384), (97, 104271703830527384), (139, 2672949829444991696), (141, 2621226100794330552), (185, 2774496520945303790), (190, 104271703830527384), (230, 2875190397662875358), (232, 2775349335728044316), (233, 2738214674076705105), (276, 3032401252568598476), (322, 2876043212445615884), (324, 52547975179866240), (325, 824246529205096), (327, 824246529205096), (368, 2876896027228356410), (371, 2739920303642186157), (374, 824246529205096), (414, 3034106882134079528), (420, 824246529205096), (460, 2776202150510784842), (462, 2571208001709150460), (466, 1352322326730372), (506, 2877748842011096936), (508, 2735816680891123290), (552, 3038916704236271470), (554, 24028840388729556), (598, 8957865050999944816), (600, 716278543537091372), (644, 18300610171401521880), (646, 2440465928585692660), (648, 1999455762064383968), (690, 30610512492064638588), (692, 28933094655840851568), (694, 3234537862016650688), (736, 31405909995245808224), (738, 3319093810357027872), (782, 81385613891818533840), (784, 10026394532078100488), (829, 0), (875, 0), (921, 0), (966, 103009044380268067232)]

def gainCerts2 : List (Nat × GainCert) := [(0, ⟨32504766358914961008, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000002000026fc5a47060d7d42800009a9bf0b2994589ba000000af6965eb36dc14800013537e165328b137200002756659291883e8280000057b4b2f59b6e0a1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c800013a61391c1a0937fa000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a114bdb6226448f080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda08000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda08000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda08000000000000000000000027efd15328dcf7688000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(6, ⟨2092671421615968648, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc28000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(23, ⟨32504766358914961008, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000002000026fc5a47060d7d42800009a9bf0b2994589ba0000015eb82cdb28b390800013537e165328b137200002756659291883e8280000057b4b2f59b6e0a1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c800013a61391c1a0937fa000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a114bdb6226448f080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda08000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda08000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda08000000000000000000000027efd15328dcf7688000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(29, ⟨2092671421615968648, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc2800000000000000000000004de76419e3f77dc28000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(32, ⟨699547559980118696, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(46, ⟨31111642497279111056, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad48000000000000000000020000020974619aa0e9388000006d0591ceb9339920000015eb82cdb28b390800012fbc9635d8d432d2000026a6fc2ca651626e8000002bda597acdb7051ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000002bda597acdb705200002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b4800013a61391c1a0937fa000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffd8bf71481a4540f87ffffd8bf71481a4540f87ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a114bdb6226448f080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000797ed0e3dced6f1480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000787eb694bdb91e9880000000000000000000000508ee54194dc2730800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda08000000000000000000000027efd15328dcf768800000000000000000000007670eec2f4527578800000000000000000000004f30600b0e97b67080000000000000000000000289f13ee6bff2fc88000000000000000000000000000000000000008000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b43223860800000000000000000000000000000000000000⟩),
(51, ⟨19077043552044674918, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002650307a4db67ea78000097eb497fb7e98f4e000000033f9932dfdd797fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffb2189be61c08823e8000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffb2189be61c08823e8000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762fac55f75bc9c380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762fac55f75bc9c380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762fac55f75bc9c380000000000000000000000762fac55f75bc9c380000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762fac55f75bc9c380000000000000000000000762fac55f75bc9c38000000000000000000000076850a705717e49780000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762fac55f75bc9c380000000000000000000000762fac55f75bc9c38000000000000000000000076850a705717e497800000000000000000000009bd1e10252ba35498000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000075da4e3b979faeef8000000000000000000000075da4e3b979faeef8000000000000000000000075da4e3b979faeef8000000000000000000000075da4e3b979faeef800000000000000000000000000000000000000800000000000000000000004fe2bb74dc852895800000000000000000000004fe2bb74dc852895800000000000000000000004fe2bb74dc852895800000000000000000000004fe2bb74dc852895800000000000000000000004fe2bb74dc852895800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c80000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(69, ⟨31111642497279111056, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad48000000000000000000020000020959c29f5be4a08000006cfeea0fe7f27320000015e9d8ddfe3aef8800012fbc9635d8d432d2000026a6fc2ca651626e8000002bda597acdb7051ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000002bda597acdb705200002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b4800013a61391c1a0937fa000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffd8bf71481a4540f87ffffd8bf71481a4540f87ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a114bdb6226448f080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000797ed0e3dced6f1480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000787eb694bdb91e9880000000000000000000000508ee54194dc2730800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda08000000000000000000000027efd15328dcf768800000000000000000000007670eec2f4527578800000000000000000000004f30600b0e97b67080000000000000000000000289f13ee6bff2fc88000000000000000000000000000000000000008000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b43223860800000000000000000000000000000000000000⟩),
(92, ⟨31111642497279111056, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad48000000000000000000020000020959c29f5be4a08000006cfeea0fe7f27320000015e9d8ddfe3aef8800009bf1691c1835f50a000026a6fc2ca651626e8000002bda597acdb705200004d4df8594ca2c4dc800009d59964a4620fa0a0000015ed2cbd66db8287fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000002bda597acdb705200002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffd8bf71481a4540f87ffffd8bf71481a4540f87ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a114bdb6226448f080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000797ed0e3dced6f1480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000787eb694bdb91e9880000000000000000000000508ee54194dc2730800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda08000000000000000000000027efd15328dcf768800000000000000000000007670eec2f4527578800000000000000000000004f30600b0e97b67080000000000000000000000289f13ee6bff2fc88000000000000000000000000000000000000008000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b43223860800000000000000000000000000000000000000⟩),
(96, ⟨19076865496691637474, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000264fdf81eeadc5658000097ea059e3bc6aa4600000002eea0d3d724377fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a480000057b4b2f59b6e0a200004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffb2189be61c08823e8000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffb2189be61c08823e8000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffff5217614c1d18147ffffff5217614c1d18147ffffff5217614c1d1814800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762f5b5d9853108180000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762f5b5d9853108180000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762f5b5d9853108180000000000000000000000762f5b5d9853108180000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762f5b5d9853108180000000000000000000000762f5b5d98531081800000000000000000000007684b977f80f2b5580000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000762f5b5d9853108180000000000000000000000762f5b5d98531081800000000000000000000007684b977f80f2b55800000000000000000000009bd19009f3b17c078000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000075d9fd433896f5ad8000000000000000000000075d9fd433896f5ad8000000000000000000000075d9fd433896f5ad8000000000000000000000075d9fd433896f5ad800000000000000000000000000000000000000800000000000000000000004fe26a7c7d7c6f53800000000000000000000004fe26a7c7d7c6f53800000000000000000000004fe26a7c7d7c6f53800000000000000000000004fe26a7c7d7c6f53800000000000000000000004fe26a7c7d7c6f53800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c80000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed080000000000000000000000289db9f1dcbfdf5480000000000000000000000000000000000000080000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd88000000000000000000000000ade89eb3e2e7ec8000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(98, ⟨703460923102704951, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c7200000002eea0d3d7243780000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000002c7d62bc28083800000000000000000000000002c7d62bc28083800000000000000000000000002c7d62bc28083800000000000000000000000002c7d62bc28083800000000000000000000000002c7d62bc28083800000000000000000000000000000000000000⟩),
(115, ⟨31111642497279111056, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000002000001efdbc6a753b41c800000669f6b11e5e6522000001451f91e7db7e74800009bf1691c1835f50a000026a6fc2ca651626e8000002bda597acdb705200004d4df8594ca2c4dc800009d59964a4620fa0a0000015ed2cbd66db8287fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000002bda597acdb705200002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffd8bf71481a4540f87ffffd8bf71481a4540f87ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a114bdb6226448f080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a06a018162ec134880000000000000000000000a0bf5f9bc2a82e1c80000000000000000000000a06a018162ec134880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000797ed0e3dced6f1480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000a014a367032ff87480000000000000000000000a014a367032ff874800000000000000000000009fbf454ca373dda080000000000000000000000787eb694bdb91e9880000000000000000000000508ee54194dc2730800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000009fbf454ca373dda0800000000000000000000009fbf454ca373dda08000000000000000000000027efd15328dcf768800000000000000000000007670eec2f4527578800000000000000000000004f30600b0e97b67080000000000000000000000289f13ee6bff2fc88000000000000000000000000000000000000008000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b432238608000000000000000000000000af429b43223860800000000000000000000000000000000000000⟩),
(138, ⟨19503337516014927600, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000002000026fc5a47060d7d42800009a9bf0b2994589ba000000af6965eb36dc14800013537e165328b137200002756659291883e8280000057b4b2f59b6e0a1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f987518880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c8000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(143, ⟨698353308315241208, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004d36a0b76981513a800000000000000000000004d36a0b76981513a8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(161, ⟨19503337516014927600, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad480000000000000000000200002650307a4db67ea78000097eb497fb7e98f4e000000af5c166d9459c8800013537e165328b137200002756659291883e8280000057b4b2f59b6e0a1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a48000002c3a8b48a2b40f200004e984e4706824dfe80000a282ee012d9f1e92000000b0ea2d228ad03c, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f987518880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c8000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(166, ⟨697159056650363720, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00004de78ae48c0c217680000a282ee012d9f1e92000000b0ea2d228ad03c, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(184, ⟨19503337516014927600, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad48000000000000000000020000264fdf81eeadc5658000097ea059e3bc6aa46000000af4ec6eff1d77c7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a480000057b4b2f59b6e0a200004de78ae48c0c217680000a282ee012d9f1e920000015ed2cbd66db828, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffff5217614c1d18147ffffff5217614c1d18147ffffff5217614c1d1814800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f987518880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c8000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed080000000000000000000000289db9f1dcbfdf5480000000000000000000000000000000000000080000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd88000000000000000000000000ade89eb3e2e7ec8000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(207, ⟨19503337516014927600, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad48000000000000000000020000264fdf81eeadc5658000097ea059e3bc6aa460000015e9d8ddfe3aef87fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b480001379e2b92303085da000028a0bb804b67c7a480000057b4b2f59b6e0a200004de78ae48c0c217680000a282ee012d9f1e920000015ed2cbd66db828, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffff5217614c1d18147ffffff5217614c1d18147ffffff5217614c1d1814800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f987518880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c8000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdfa2a651b9eed080000000000000000000000289db9f1dcbfdf5480000000000000000000000000000000000000080000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd88000000000000000000000000ade89eb3e2e7ec8000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(210, ⟨746109995941776180, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00004de78ae48c0c217680000a282ee012d9f1e920000015ed2cbd66db828, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000000000000000000008000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(230, ⟨18110213654379077648, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad48000000000000000000020000015a0afbaf6a0d24800000412b3853eb7c942000000af4ec6eff1d77c800009bf1691c1835f50a000026a6fc2ca651626e8000002bda597acdb7051ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c7200000002eea0d3d7243780000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e920000015ed2cbd66db828, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd8102eacd72308987ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308987ffffd812f68302e5891b7ffffd8102eacd72308988000000000000000000007ffffff54df3777df98977ffffff54df3777df98977ffffff54df3777df98977ffffff54df3777df9897800000000000000000000800000000000000000000, 0x24924924924924924924924924924924a449, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f987518880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000787a302e3a0f1be0800000000000000000000007924ec62f98751888000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c800000000000000000000007824d213da53010c8000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000078cf8e4899cb36b480000000000000000000000787a302e3a0f1be0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000007824d213da53010c8000000000000000000000077cf73f97a96e638800000000000000000000004fe26a7c7d7c6f538000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000077cf73f97a96e6388000000000000000000000077cf73f97a96e638800000000000000000000004fdcdad025f76e4d8000000000000000000000027f29929549f77eb80000000000000000000000000000000000000080000000000000000000000015909673c034f5580000000000000000000000015bd13d67c5cfd880000000000000000000000015bd13d67c5cfd88000000000000000000000000ade89eb3e2e7ec8000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(253, ⟨9403686355514720684, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000002000026fc5a47060d7d42800009a9bf0b2994589ba000000af6965eb36dc147fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80000a11558e0c2b6d7c2000027eff81dd0f19b1c8000000009b2aa0528ed200004de78ae48c0c217680000a282ee012d9f1e920000015ed2cbd66db828, 0x8000000000000000000008000000000000000000008000000000000000000007ffffd8102eacd72308988000000000000000000008000000000000000000008000000000000000000007ffffd7bad0927766edc48000000000000000000008000000000000000000007ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd7bad0927766edc47ffffd7bad0927766edc48000000000000000000007ffffd8102eacd72308987ffffd8102eacd72308988000000000000000000007ffffff5217614c1d18147ffffff5217614c1d1814800000000000000000000800000000000000000000, 0x249249249249249249, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000508a5edb113224788000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000050dfbcf570ee3f4c8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000050dfbcf570ee3f4c80000000000000000000000508a5edb1132247880000000000000000000000000000000000000080000000000000000000000503500c0b17609a480000000000000000000000508a5edb1132247880000000000000000000000503500c0b17609a4800000000000000000000000000000000000000800000000000000000000004fdfa2a651b9eed0800000000000000000000004fdfa2a651b9eed0800000000000000000000004fdfa2a651b9eed0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000508a5edb1132247880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000503500c0b17609a480000000000000000000000503500c0b17609a4800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000004fdfa2a651b9eed08000000000000000000000027efd15328dcf7688000000000000000000000000000000000000008000000000000000000000000ade89eb3e2e7ec8000000000000000000000000ade89eb3e2e7ec8000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(255, ⟨597125832438744, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000000026caa814a3b4, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(257, ⟨55289587063319, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000000602165b3dea8480000000c51c206a51c720000000026caa814a3b4, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000003138e29f5c2ed80000000000000000000000000000000000000080000000000000000000000000025e850611f85800000000000000000000000000000000000000⟩),
(276, ⟨8904609099323733590, 0x800009933c3846b5a84ba000025f792c6bb1a865a800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00004de78ae48c0c217680000a282ee012d9f1e920000015ed2cbd66db828, 0x8000000000000000000007ffffd7bad0927766edc48000000000000000000007ffffb2189be61c08823e7ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000004e3cc23443b39896800000000000000000000000000000000000000800000000000000000000004de76419e3f77dc28000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000000000000000000008000000000000000000000000ade89eb3e2e7ec800000000000000000000000000000000000000⟩),
(299, ⟨2902374808232265236, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c72000000af6965eb36dc14, 0x8000000000000000000007ffffd7bad0927766edc48000000000000000000007ffffd7bad0927766edc47ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000289a8d87e8552d108000000000000000000000000000000000000008000000000000000000000028452f6d8899123c8000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf7688000000000000000000000000000000000000008000000000000000000000000af429b43223860800000000000000000000000000000000000000⟩),
(322, ⟨2902374808232265236, 0x8000002aaf0d2fde0d6a2000000555e1a5fbc1ad4800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002845563830adb5f0800009fbfe07743c66c720000015eb82cdb28b390, 0x8000000000000000000007ffffd7bad0927766edc48000000000000000000007ffffd7bad0927766edc47ffffd8102eacd7230898800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000289a8d87e8552d108000000000000000000000000000000000000008000000000000000000000028452f6d8899123c8000000000000000000000027efd15328dcf7688000000000000000000000027efd15328dcf768800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027efd15328dcf76880000000000000000000000000000000000000080000000000000000000000015e916233140fdc800000000000000000000000000000000000000⟩),
(323, ⟨2486349463495882, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000091ae4e6092449800000018b4fc31d20386000000033f9932dfdd79, 0x8000000000000000000007fffffffa24b44cd6b9308000000000000000000007fffffffa24b44cd6b9307fffffffd125a266b5c98800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000008c8f18cbdea38800000000000000000000000000000000000000800000000000000000000000005db4bb32946d0800000000000000000000000002eda5d994a368800000000000000000000000002eda5d994a368800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000062c5cb4c0fcb28000000000000000000000000000000000000008000000000000000000000000033eb6db2c594a800000000000000000000000000000000000000⟩),
(345, ⟨2877733883633442100, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000027efb839eff5e6d1800009fb32a5059850da6000000af5c166d9459c8, 0x8000000000000000000007ffffd81048a867bd9d5e8000000000000000000007ffffd81048a867bd9d5e7ffffd813364e415240c6800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000027f2a4fd71d7060a8000000000000000000000000000000000000008000000000000000000000027efb757984262a28000000000000000000000027ecc9b1beadbf3a8000000000000000000000027ecc9b1beadbf3a800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027ecc9b1beadbf3a8000000000000000000000000000000000000008000000000000000000000000af5b3415e0d599800000000000000000000000000000000000000⟩),
(346, ⟨53385831584951930, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000bdc48b63ec579c8000002eb5b96295ed0d200000005c353b5e5e878, 0x8000000000000000000007ffffff42623f44284c188000000000000000000007ffffff42623f44284c187ffffff454fe51dbcef80800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000c08b66956c57508000000000000000000000000000000000000008000000000000000000000000bd9dc0bbd7b3e88000000000000000000000000bab01ae24310808000000000000000000000000bab01ae2431080800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000bad60332a43005800000000000000000000000000000000000000800000000000000000000000005c2715e326449800000000000000000000000000000000000000⟩),
(351, ⟨53087323223327995, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000000bcb50d7f10ee1d8000002e71d9e95f12ad600000005c353b5e5e878, 0x8000000000000000000007ffffff4371bd2903b5978000000000000000000007ffffff4371bd2903b5977ffffff465f63029858ff800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000000bf7be8b090edd18000000000000000000000000000000000000008000000000000000000000000bc8e42d6fc4a698000000000000000000000000b9a09cfd67a7018000000000000000000000000b9a09cfd67a701800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000b9c6854dc8c686800000000000000000000000000000000000000800000000000000000000000005c2715e326449800000000000000000000000000000000000000⟩),
(368, ⟨2876881068850701574, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000027ecb09885c6aea3800009fa70bcab0c82cee000000af4ec6eff1d77c, 0x8000000000000000000007ffffd8135049d1ecd58c8000000000000000000007ffffd8135049d1ecd58c7ffffd8163defab8178f4800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000027ef9d5c07a7cddc8000000000000000000000000000000000000008000000000000000000000027ecafb62e132a748000000000000000000000027e9c210547e870c8000000000000000000000027e9c210547e870c800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027e9c210547e870c8000000000000000000000000000000000000008000000000000000000000000af4de4983e534d800000000000000000000000000000000000000⟩),
(391, ⟨2876881068850701574, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000027ecb09885c6aea3800009fa70bcab0c82cee000001451f91e7db7e74, 0x8000000000000000000007ffffd8135049d1ecd58c8000000000000000000007ffffd8135049d1ecd58c7ffffd8163defab8178f4800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000027ef9d5c07a7cddc8000000000000000000000000000000000000008000000000000000000000027ecafb62e132a748000000000000000000000027e9c210547e870c8000000000000000000000027e9c210547e870c800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027e9c210547e870c8000000000000000000000000000000000000008000000000000000000000001451eaf9027fa45800000000000000000000000000000000000000⟩),
(392, ⟨105109560235613074, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000017561181c39a52f8000005c9cdc90a94071e000000060f25c32dbda2, 0x8000000000000000000007fffffe8a9fca3b79df008000000000000000000007fffffe8a9fca3b79df007fffffe8d8d70150e8268800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000001784ddb9e1ac4688000000000000000000000000000000000000008000000000000000000000001756035c4862100800000000000000000000000172728feaf17d98800000000000000000000000172728feaf17d98800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000172728feaf17d988000000000000000000000000000000000000008000000000000000000000000060e436b7a3973800000000000000000000000000000000000000⟩),
(414, ⟨2876028254067961048, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000027e9a8f71b977675800009f9aed45080b4c36000000a28fc8f3edbf3a, 0x8000000000000000000007ffffd81657eb3c1c0dba8000000000000000000007ffffd81657eb3c1c0dba7ffffd819459115b0b122800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000027ec95ba9d7895ae8000000000000000000000000000000000000008000000000000000000000027e9a814c3e3f2468000000000000000000000027e6ba6eea4f4ede8000000000000000000000027e6ba6eea4f4ede800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000027e6ba6eea4f4ede8000000000000000000000000000000000000008000000000000000000000000a28ee69c3a3b0b800000000000000000000000000000000000000⟩),
(415, ⟨2569487413766014572, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000023a89bb1f43e9009800008e96b8306aa7b286000000a28fc8f3edbf3a, 0x8000000000000000000007ffffdc5765306374f4268000000000000000000007ffffdc5765306374f4267ffffdc5a52d63d09978e800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000023ab8875761faf428000000000000000000000000000000000000008000000000000000000000023a89acf9c8b0bda8000000000000000000000023a5ad29c2f668728000000000000000000000023a5ad29c2f66872800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000023a5ad29c2f668728000000000000000000000000000000000000008000000000000000000000000a28ee69c3a3b0b800000000000000000000000000000000000000⟩),
(437, ⟨2672934871067336860, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002518209c059b6a39800009454cbd8b01b1b46000000a28fc8f3edbf3a, 0x8000000000000000000007ffffdae7e046521819f68000000000000000000007ffffdae7e046521819f67ffffdaeacdec2bacbd5e800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000251b0d5f877c89728000000000000000000000000000000000000008000000000000000000000025181fb9ade7e60a8000000000000000000000025153213d45342a28000000000000000000000025153213d45342a2800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000025153213d45342a28000000000000000000000000000000000000008000000000000000000000000a28ee69c3a3b0b800000000000000000000000000000000000000⟩),
(438, ⟨105109560235613074, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000017561181c39a52f8000005c9cdc90a94071e000000060f25c32dbda2, 0x8000000000000000000007fffffe8a9fca3b79df008000000000000000000007fffffe8a9fca3b79df007fffffe8d8d70150e8268800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000001784ddb9e1ac4688000000000000000000000000000000000000008000000000000000000000001756035c4862100800000000000000000000000172728feaf17d98800000000000000000000000172728feaf17d98800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000172728feaf17d988000000000000000000000000000000000000008000000000000000000000000060e436b7a3973800000000000000000000000000000000000000⟩),
(460, ⟨2672082056284596334, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000251518fa9b6c320b800009448ad53075e3a8e000000a28279764b3cee, 0x8000000000000000000007ffffdaeae7e7bc4752248000000000000000000007ffffdaeae7e7bc4752247ffffdaedd58d95dbf58c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000251805be1d4d5144800000000000000000000000000000000000000800000000000000000000002515181843b8addc8000000000000000000000025122a726a240a748000000000000000000000025122a726a240a74800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000025122a726a240a748000000000000000000000000000000000000008000000000000000000000000a281971e97b8bf800000000000000000000000000000000000000⟩),
(461, ⟨104512543512365204, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000173421c5282d2318000005c151d9e3b8bb26000000a28279764b3cee, 0x8000000000000000000007fffffe8cbec60530b1fe8000000000000000000007fffffe8cbec60530b1fe7fffffe8fac6bdec55566800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000001762edfd463f16a8000000000000000000000000000000000000008000000000000000000000001734139facf4e028000000000000000000000001705394213aaa9a8000000000000000000000001705394213aaa9a800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000001705394213aaa9a8000000000000000000000000000000000000008000000000000000000000000a281971e97b8bf800000000000000000000000000000000000000⟩),
(483, ⟨2669398905731142832, 0x8000000176d2ecca51b4200000002eda5d994a368800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000250b90aaefce1e4d8000094228c1458e5eb96000000a28279764b3cee, 0x8000000000000000000007ffffdaf4703767e565e28000000000000000000007ffffdaf4703767e565e27ffffdaf75ddd417a094a800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000000250e7d6e71af3d8680000000000000000000000000000000000000080000000000000000000000250b8fc8981a9a1e800000000000000000000002508a222be85f6b6800000000000000000000002508a222be85f6b6800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000002508a222be85f6b68000000000000000000000000000000000000008000000000000000000000000a281971e97b8bf800000000000000000000000000000000000000⟩)]

def lossCerts2 : List (Nat × Nat) := [(0, 167854724357303115412), (4, 159613137849840261968), (13, 48057680777459112), (47, 161985573086014468046), (56, 150036849011555710872), (60, 3062945544625001026), (61, 48057680777459112), (65, 48057680777459112), (92, 177197469477704692476), (97, 161337325234888863256), (99, 160896315068367554564), (103, 6077833408472542940), (139, 156116421814725820680), (146, 153101533950878278766), (147, 151421348417852434504), (184, 189507371798367809184), (187, 162131397168319821284), (193, 1432557087074182744), (197, 1432557087074182744), (230, 240282473198121704436), (276, 167904521432778141392), (279, 156166218890200846660), (281, 151421348417852434504), (284, 151421348417852434504), (287, 48057680777459112), (322, 186590011673581295520), (324, 162035370161489494026), (325, 154869723187949637080), (328, 153987702854907019696), (332, 3062945544625001026), (368, 211209816314907528936), (370, 209532398478683741916), (414, 212005213818088698572), (416, 207854980642459954896), (418, 150086646087030736852), (420, 11996781755236216286), (460, 212800611321269868208), (506, 167954318508253167372), (510, 48057680777459112), (552, 162085167236964520006), (554, 150136443162505762832), (558, 80239453046638568), (598, 168004115583728193352), (600, 159762529076265339908), (644, 177346860704129770416), (646, 1464738859343362200), (690, 522819567588238010560), (692, 40048647641186361944), (736, 1071169523509342426232), (738, 1043082707324453645880), (782, 1121149227405915151848), (784, 114658668882810119944), (828, 1843324491285362844712), (832, 200044015471290735368), (874, 3451855420894695399912), (876, 271950397071790846648), (920, 4594120015865351540720), (922, 529886441913209250328), (966, 8925447754878230945784)]

def gainCerts3 : List (Nat × GainCert) := [(0, ⟨8508840946784111941672, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(1, ⟨365699225837265419736, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(23, ⟨4954432251077174885376, 0x0, 0x0, 0x0, 0x0, 0x0⟩),
(24, ⟨203235854361236451216, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80024bf8c9a3670dfb2aa00091b8f5a523458b4128000000235549623c932a0011c4b5e00ecd288016800250f374e0a560e5572000028474e82b9ba061480047b3d164fcb94d8582000943cdd3829583955c80000a11d3a0ae6e818520011ecf4593f2e536160800250f374e0a560e5572000028474e82b9ba0614, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(46, ⟨1897924398791952006736, 0x80000a29e61db3ef9c4c200001453cc3b67df38988000000000000000000020008e56a15b064c2a1d080023445925d3f38da4e2000027efc3b864139d348004688b24ba7e71b49c20008f9060d2d60f7066c800013f7e1dc3209ce9a1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80024bf8c9a3670dfb2aa00091b8f5a523458b4128000000235549623c932a0011c4b5e00ecd288016800250f374e0a560e5572000028474e82b9ba061480047b3d164fcb94d8582000943cdd3829583955c80000a11d3a0ae6e818520011ecf4593f2e536160800250f374e0a560e5572000028474e82b9ba0614, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6d025aec4bc5738208000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6d025aec4bc5738208000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6d025aec4bc5738208000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b88000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae5080000000000000000000024bf6944ed0ea31f808000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae5080000000000000000000024ab1578b1a6c3e6e88000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae508000000000000000000002496c1ac763ee4ae5080000000000000000000024ab1578b1a6c3e6e88000000000000000000002496c1ac763ee4ae5080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b8800000000000000000000000000000000000000800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b8800000000000000000000246e1a13ff6f263d2080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b8800000000000000000000246e1a13ff6f263d208000000000000000000001b8f8ef3b1cafa57a080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000024826de03ad70575b880000000000000000000024826de03ad70575b8800000000000000000000246e1a13ff6f263d208000000000000000000001b52938eff935cadd880000000000000000000012370d09ffb7931e90800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000246e1a13ff6f263d20800000000000000000000246e1a13ff6f263d20800000000000000000000091b8684ffdbc98f488000000000000000000001b52938eff935cadd880000000000000000000012370d09ffb7931e90800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(47, ⟨121969359730733024608, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00092fe3268d9c37ecaa800246e3d6948d162d04a00000008d552588f24ca8004712d7803b34a2005a000943cdd3829583955c80000a11d3a0ae6e818520011ecf4593f2e536160800250f374e0a560e5572000028474e82b9ba0614, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c80000000000000000000011c4ad0abc74995b4c800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(69, ⟨1138782486389162357920, 0x80000a29e61db3ef9c4c200001453cc3b67df38988000000000000000000020008e56a15b064c2a1d080023445925d3f38da4e2000027efc3b864139d348004688b24ba7e71b49c20008f9060d2d60f7066c800013f7e1dc3209ce9a1ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00092fe3268d9c37ecaa800246e3d6948d162d04a00000008d552588f24ca8004712d7803b34a2005a000943cdd3829583955c80000a11d3a0ae6e818520011ecf4593f2e536160800250f374e0a560e5572000028474e82b9ba0614, 0x8000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6d025aec4bc5738208000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b87fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000008000000000000000000007fff6e4797b00243670b87fff6d025aec4bc5738207fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000008000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6d025aec4bc5738208000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b87fff6e4797b00243670b8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b7b3b2776631b1f088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b7b3b2776631b1f088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b7b3b2776631b1f088000000000000000000001ba3e2bfed32d990388000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b7b3b2776631b1f088000000000000000000001ba3e2bfed32d990388000000000000000000001b8f8ef3b1cafa57a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b7b3b2776631b1f088000000000000000000001ba3e2bfed32d990388000000000000000000001b8f8ef3b1cafa57a08000000000000000000001b7b3b2776631b1f088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b66e75b3afb3be6708000000000000000000001b66e75b3afb3be6708000000000000000000001b66e75b3afb3be6708000000000000000000001b66e75b3afb3be6708000000000000000000000000000000000000008000000000000000000001b52938eff935cadd88000000000000000000001b52938eff935cadd88000000000000000000001b52938eff935cadd88000000000000000000001b52938eff935cadd88000000000000000000001b52938eff935cadd8800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b66e75b3afb3be6708000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b66e75b3afb3be6708000000000000000000001b8f8ef3b1cafa57a08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b66e75b3afb3be6708000000000000000000001b8f8ef3b1cafa57a08000000000000000000001b7b3b2776631b1f088000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b66e75b3afb3be6708000000000000000000001b52938eff935cadd880000000000000000000012370d09ffb7931e908000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001b52938eff935cadd88000000000000000000001b52938eff935cadd880000000000000000000012370d09ffb7931e90800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(70, ⟨40702865100229598000, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80024bf8c9a3670dfb2aa00091b8f5a523458b4128000000235549623c932a0011c4b5e00ecd288016800250f374e0a560e5572000028474e82b9ba0614, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000119c6e918c136e7a02800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000119c6e918c136e7a02800000000000000000000119c6e918c136e7a02800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(71, ⟨104426677466827044, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80024bf8c9a3670dfb2aa00091b8f5a523458b4128000000235549623c932a00092fe3268d9c37ecaa800246e3d6948d162d04a00000008d552588f24ca, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000092fda513b43a8c7e0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000092fda513b43a8c7e0800000000000000000000092fda513b43a8c7e0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(92, ⟨549109428429444264656, 0x80000a29e61db3ef9c4c200001453cc3b67df38988000000000000000000020008e56a15b064c2a1d080023445925d3f38da4e2000027efc3b864139d347fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80024bf8c9a3670dfb2aa00091b8f5a523458b4128000000235549623c932a0011c4b5e00ecd288016800250f374e0a560e557200004fdf8770c8273a68, 0x8000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000007fff6d025aec4bc5738208000000000000000000008000000000000000000007fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000007fff6e4797b00243670b87fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b88000000000000000000007ffffd867c711f192cbac7ffffd867c711f192cbac800000000000000000000800000000000000000000, 0x249249249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000125fb4a27687518fc08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001274086eb1ef30c8588000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001274086eb1ef30c858800000000000000000000125fb4a27687518fc0800000000000000000000000000000000000000800000000000000000000124b60d63b1f725728800000000000000000000125fb4a27687518fc0800000000000000000000124b60d63b1f72572880000000000000000000000000000000000000080000000000000000000012370d09ffb7931e9080000000000000000000012370d09ffb7931e9080000000000000000000012370d09ffb7931e90800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000125fb4a27687518fc0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000124b60d63b1f725728800000000000000000000124b60d63b1f72572880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000012370d09ffb7931e90800000000000000000000091b8684ffdbc98f4880000000000000000000000000000000000000080000000000000000000000279838ee0e6d345480000000000000000000000279838ee0e6d345480000000000000000000000279838ee0e6d3454800000000000000000000000000000000000000⟩),
(94, ⟨34808892488942348, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00092fe3268d9c37ecaa800246e3d6948d162d04a00000008d552588f24ca, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000⟩),
(96, ⟨3205114095319029, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0000015e4dbbd77f901a8000002ce461c601d69ca00000008d552588f24ca, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000b35f3dfbd5005b800000000000000000000000000000000000000800000000000000000000000008a3093c5ccab3800000000000000000000000000000000000000⟩),
(115, ⟨508510990006681493700, 0x80000a29e61db3ef9c4c200001453cc3b67df38988000000000000000000020000788110a4c3873b3c8000190b511a56ea00a9200004fd9782df3c8ca0c7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff80024bf8c9a3670dfb2aa00091b8f5a523458b412800009fbf0ee1904e74d200092fe3268d9c37ecaa800246e3d6948d162d04a000027efc3b864139d34, 0x8000000000000000000008000000000000000000008000000000000000000007fff6e4797b00243670b88000000000000000000008000000000000000000008000000000000000000007fff6d025aec4bc5738208000000000000000000008000000000000000000007fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000007fff6e4797b00243670b87fff6d025aec4bc5738207fff6d025aec4bc5738208000000000000000000007fff6e4797b00243670b87fff6e4797b00243670b8800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249249249249249, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000125fb4a27687518fc08000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001274086eb1ef30c8588000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000001274086eb1ef30c858800000000000000000000125fb4a27687518fc0800000000000000000000000000000000000000800000000000000000000124b60d63b1f725728800000000000000000000125fb4a27687518fc0800000000000000000000124b60d63b1f72572880000000000000000000000000000000000000080000000000000000000012370d09ffb7931e9080000000000000000000012370d09ffb7931e9080000000000000000000012370d09ffb7931e90800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000125fb4a27687518fc0800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000124b60d63b1f725728800000000000000000000124b60d63b1f72572880000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000012370d09ffb7931e9080000000000000000000009436d7365e74e07b28000000000000000000000000000000000000008000000000000000000000027e6ee660b84786a8000000000000000000000027e6ee660b84786a8000000000000000000000027e6ee660b84786a800000000000000000000000000000000000000⟩),
(117, ⟨2910056426658888566, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00092fe3268d9c37ecaa800246e3d6948d162d04a000027efc3b864139d34, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f488000000000000000000000000000000000000008000000000000000000000027e6ee660b84786a800000000000000000000000000000000000000⟩),
(118, ⟨54104596216775077, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000213228b069959ca8000005a199591c84908a000000bdaa2187a8ee7a, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000168340d2aeeca0b8000000000000000000000000000000000000008000000000000000000000000bd77d86b769463800000000000000000000000000000000000000⟩),
(126, ⟨53806087855151142, 0x7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000212130d21bdf04b80000059d5b618916ea8e000000bc9aa3a2cd84fb, 0x800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000007c00000000000000000000000000000000000008000000000000000000000000000000000000007c00000000000000000000000000000000000007c00000000000000000000000000000000000007c0000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000167248f4613608c8000000000000000000000000000000000000008000000000000000000000000bc685a869b2ae4800000000000000000000000000000000000000⟩),
(138, ⟨169503663335560497900, 0x80000a29e61db3ef9c4c200001453cc3b67df3898800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00092fe3268d9c37ecaa800246e3d6948d162d04a000027efc3b864139d34, 0x8000000000000000000007fff6d025aec4bc5738208000000000000000000007fff6d025aec4bc5738207fff6e4797b00243670b8800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000009442e1d76ab880078800000000000000000000000000000000000000800000000000000000000092fda513b43a8c7e0800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f488000000000000000000000000000000000000008000000000000000000000027e6ee660b84786a800000000000000000000000000000000000000⟩),
(161, ⟨169503663335560497900, 0x80000a29e61db3ef9c4c200001453cc3b67df3898800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00092fe3268d9c37ecaa800246e3d6948d162d04a00004fd9782df3c8ca0c, 0x8000000000000000000007fff6d025aec4bc5738208000000000000000000007fff6d025aec4bc5738207fff6e4797b00243670b8800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000009442e1d76ab880078800000000000000000000000000000000000000800000000000000000000092fda513b43a8c7e0800000000000000000000091b8684ffdbc98f48800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091b8684ffdbc98f48800000000000000000000000000000000000000800000000000000000000004fd0a2db9b39a542800000000000000000000000000000000000000⟩),
(162, ⟨144947096551263802, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00000213228b069959ca8000005a199591c84908a000000bdaa2187a8ee7a, 0x8000000000000000000007fffffeaa8796810f94b08000000000000000000007fffffeaa8796810f94b07ffffff5543cb4087ca58800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000000200349e3e68a0f880000000000000000000000000000000000000080000000000000000000000015578697ef06b508000000000000000000000000aabc34bf7835a88000000000000000000000000aabc34bf7835a8800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000168340d2aeeca0b8000000000000000000000000000000000000008000000000000000000000000bd77d86b769463800000000000000000000000000000000000000⟩),
(184, ⟨168003150243249512950, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091b892c59d146197e800246b79c09447378f5a000027ecbc16f9e46506, 0x8000000000000000000007fff6e47fa8f887490b4c8000000000000000000007fff6e47fa8f887490b4c7fff6e52a652d46c140f4800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091c2b133c382f2a5c800000000000000000000000000000000000000800000000000000000000091b80570778b6f4b4800000000000000000000091ad59ad2b93ebf0c800000000000000000000091ad59ad2b93ebf0c800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091ade3ddbf59b89bf8000000000000000000000000000000000000008000000000000000000000027ec89cdddb20aef800000000000000000000000000000000000000⟩),
(207, ⟨168003150243249512950, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091b892c59d146197e800246b79c09447378f5a000027ecbc16f9e46506, 0x8000000000000000000007fff6e47fa8f887490b4c8000000000000000000007fff6e47fa8f887490b4c7fff6e52a652d46c140f4800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091c2b133c382f2a5c800000000000000000000000000000000000000800000000000000000000091b80570778b6f4b4800000000000000000000091ad59ad2b93ebf0c800000000000000000000091ad59ad2b93ebf0c800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091ade3ddbf59b89bf8000000000000000000000000000000000000008000000000000000000000027ec89cdddb20aef800000000000000000000000000000000000000⟩),
(230, ⟨168003150243249512950, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091b892c59d146197e800246b79c09447378f5a00004fd368eb1f6a59b0, 0x8000000000000000000007fff6e47fa8f887490b4c8000000000000000000007fff6e47fa8f887490b4c7fff6e52a652d46c140f4800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091c2b133c382f2a5c800000000000000000000000000000000000000800000000000000000000091b80570778b6f4b4800000000000000000000091ad59ad2b93ebf0c800000000000000000000091ad59ad2b93ebf0c800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091ade3ddbf59b89bf800000000000000000000000000000000000000800000000000000000000004fd336a20337ff99800000000000000000000000000000000000000⟩),
(231, ⟨150135477822027082430, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0008239272f363446246800208b9edafa8f30b27a00004fd368eb1f6a59b0, 0x8000000000000000000007fff7dc76625ef54ac2848000000000000000000007fff7dc76625ef54ac2847fff7dd211e93b4c2f82c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000008243459d5ca2d73248000000000000000000000000000000000000008000000000000000000000823899da10ab53d7c8000000000000000000000822dee16c4b3d07d48000000000000000000000822dee16c4b3d07d4800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000822e784758799d287800000000000000000000000000000000000000800000000000000000000004fd336a20337ff99800000000000000000000000000000000000000⟩),
(233, ⟨3111777279621346604, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002b355645b9c46cb480000aa2a6843e930dc32000001756c9690575b92, 0x8000000000000000000007ffffd4d37f0c9ecab8168000000000000000000007ffffd4d37f0c9ecab8167ffffd57e3b415e42edbe800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000002bd73d2820ad7d92800000000000000000000000000000000000000800000000000000000000002b2c80f3613547ea800000000000000000000002a81c4bea1bd1242800000000000000000000002a81c4bea1bd1242800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000002a8a67c7de19dcf58000000000000000000000000000000000000008000000000000000000000001753a4d7425017b800000000000000000000000000000000000000⟩),
(253, ⟨212054045553085044150, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000b7ed4c1351994428b8002df8a814016870338e00004fd368eb1f6a59b0, 0x8000000000000000000007fff4812b7114029e178c8000000000000000000007fff4812b7114029e178c7fff481d62d48c2164d34800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000b7f7f4b20bcda1e1c8000000000000000000000000000000000000008000000000000000000000b7ed48eebfd61e8748000000000000000000000b7e29d2b73de9b2cc8000000000000000000000b7e29d2b73de9b2cc800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000b7e29d2b73de9b2cc800000000000000000000000000000000000000800000000000000000000004fd336a20337ff99800000000000000000000000000000000000000⟩),
(254, ⟨162084201896485839604, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0008c95c3527402d4fc98002322c5e3ca02d46886000001756c9690575b92, 0x8000000000000000000007fff736a3fd21dc050a4e8000000000000000000007fff736a3fd21dc050a4e7fff7374eb9569b7d3ff6800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000008ca06bf12e3732b5a80000000000000000000000000000000000000080000000000000000000008c95c02de23faf5b280000000000000000000008c8b146a96482c00a80000000000000000000008c8b146a96482c00a800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000008c8b146a96482c00a8000000000000000000000000000000000000008000000000000000000000001753a4d7425017b800000000000000000000000000000000000000⟩),
(256, ⟨3111777279621346604, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00002b355645b9c46cb480000aa2a6843e930dc32000001756c9690575b92, 0x8000000000000000000007ffffd4d37f0c9ecab8168000000000000000000007ffffd4d37f0c9ecab8167ffffd57e3b415e42edbe800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000002bd73d2820ad7d92800000000000000000000000000000000000000800000000000000000000002b2c80f3613547ea800000000000000000000002a81c4bea1bd1242800000000000000000000002a81c4bea1bd1242800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000002a8a67c7de19dcf58000000000000000000000000000000000000008000000000000000000000001753a4d7425017b800000000000000000000000000000000000000⟩),
(276, ⟨186638843408577641098, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe000a1e1fd1833378275f8002875d45539cfffc6de000027e9b4758fb52cd8, 0x8000000000000000000007fff5e1e060c5e8ba32b88000000000000000000007fff5e1e060c5e8ba32b87fff5e28b1cfaa8326860800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000a1eca5b6ed6be02f08000000000000000000000000000000000000008000000000000000000000a1e1f9f3a1745cd488000000000000000000000a1d74e30557cd97a08000000000000000000000a1d74e30557cd97a0800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000a1d74e30557cd97a08000000000000000000000000000000000000008000000000000000000000027e9822c7382d2c1800000000000000000000000000000000000000⟩),
(277, ⟨162084201896485839604, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe0008c95c3527402d4fc98002322c5e3ca02d46886000027e9b4758fb52cd8, 0x8000000000000000000007fff736a3fd21dc050a4e8000000000000000000007fff736a3fd21dc050a4e7fff7374eb9569b7d3ff6800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x80000000000000000000000000000000000000080000000000000000000008ca06bf12e3732b5a80000000000000000000000000000000000000080000000000000000000008c95c02de23faf5b280000000000000000000008c8b146a96482c00a80000000000000000000008c8b146a96482c00a800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x80000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000000000000000080000000000000000000008c8b146a96482c00a8000000000000000000000000000000000000008000000000000000000000027e9822c7382d2c1800000000000000000000000000000000000000⟩),
(299, ⟨167953353167774486970, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091acf9f23725e7e8f8002468938bbacb99239e000027e9b4758fb52cd8, 0x8000000000000000000007fff6e5309325a9d3db888000000000000000000007fff6e5309325a9d3db887fff6e5db4f5a694c1130800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091b7a290f15a45a20800000000000000000000000000000000000000800000000000000000000091acf6cda562c2478800000000000000000000091a24b0a596b3eed0800000000000000000000091a24b0a596b3eed0800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091a24b0a596b3eed08000000000000000000000000000000000000008000000000000000000000027e9822c7382d2c1800000000000000000000000000000000000000⟩),
(300, ⟨6126665143468888518, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00005503bbc65fac7e9b800015163fe4680d123ce000023a8a730685c466c, 0x8000000000000000000007ffffaafc7682bc85db7c8000000000000000000007ffffaafc7682bc85db7c7ffffaba732b77bfe1124800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x8000000000000000000000000000000000000008000000000000000000000055ae45b202f25a2c800000000000000000000000000000000000000800000000000000000000005503897d437a2484800000000000000000000005458cd488401eedc800000000000000000000005458cd488401eedc800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000005458cd488401eedc8000000000000000000000000000000000000008000000000000000000000023a874e74c29ec55800000000000000000000000000000000000000⟩),
(322, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae00004a2a48f21f13d0dc, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000004a2a16a902e176c5800000000000000000000000000000000000000⟩),
(345, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000251524790f89e86e, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000002514f22ff3578e57800000000000000000000000000000000000000⟩),
(368, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000250b9c2963ebd4b0, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e9480000000000000000000000000000000000000080000000000000000000000250b69e047b97a99800000000000000000000000000000000000000⟩),
(391, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000250b9c2963ebd4b0, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e9480000000000000000000000000000000000000080000000000000000000000250b69e047b97a99800000000000000000000000000000000000000⟩),
(414, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000250b9c2963ebd4b0, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e9480000000000000000000000000000000000000080000000000000000000000250b69e047b97a99800000000000000000000000000000000000000⟩),
(437, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000250b9c2963ebd4b0, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e9480000000000000000000000000000000000000080000000000000000000000250b69e047b97a99800000000000000000000000000000000000000⟩),
(460, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000250b9c2963ebd4b0, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e9480000000000000000000000000000000000000080000000000000000000000250b69e047b97a99800000000000000000000000000000000000000⟩),
(483, ⟨167903556092299460990, 0x800000555e1a5fbc1ad42000000aabc34bf7835a8800000000000000000001ffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffe00091a1eb4f64fd3ae538002465cfe306416de2ae0000250b9c2963ebd4b0, 0x8000000000000000000007fff6e5e17d52cc5eabc48000000000000000000007fff6e5e17d52cc5eabc47fff6e68c39878bd6e16c800000000000000000000800000000000000000000800000000000000000000, 0x249249, 0x800000000000000000000000000000000000000800000000000000000000091ac93ee1f31989e4800000000000000000000000000000000000000800000000000000000000091a1e82ad33a1543c800000000000000000000091973c67874291e94800000000000000000000091973c67874291e94800000000000000000000000000000000000000800000000000000000000000000000000000000, 0x800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000091973c67874291e9480000000000000000000000000000000000000080000000000000000000000250b69e047b97a99800000000000000000000000000000000000000⟩)]

def lossCerts3 : List (Nat × Nat) := [(0, 9085037144570913370720), (2, 354693721408259540832), (46, 9090841894187377901192), (48, 354693721408259540832), (92, 9784689682763826646716), (94, 354693721408259540832), (138, 9787592057572058911952), (140, 178811599563473132616), (142, 2929477718686724400), (184, 9790494432380291177188), (186, 9307723512433239528572), (188, 2929477718686724400), (230, 10338844388301395592860), (234, 562868215229424372504), (236, 80097295282372723888), (276, 9793396807188523442424), (278, 9310625887241471793808), (322, 10341746763109627858096), (324, 81897032541343098304), (368, 30485049722540052994040), (370, 30428876090170275433336), (372, 29500452051728631907400), (414, 30585009130333198445272), (416, 29578518571810093413368), (460, 31307184394212646138136), (464, 28572028013286988381464), (466, 2334154209027757240800), (506, 61747532991960269782960), (508, 59012376611034612026288), (512, 6536629002516149744960), (552, 62469708255839717475824), (598, 62469708255839717475824), (600, 8350680171507183085152), (602, 6707399695693110975808), (644, 106015341242529739418744), (646, 98513266599913274171408), (690, 107157605837500395559552), (692, 99029138689596110978768), (737, 0), (783, 0), (829, 0), (875, 0), (921, 0), (966, 115820261315526154369680)]

def gainCerts (t : Nat) : List (Nat × GainCert) :=
  #[gainCerts0,gainCerts1,gainCerts2,gainCerts3].getD t []
def lossCerts (t : Nat) : List (Nat × Nat) :=
  #[lossCerts0,lossCerts1,lossCerts2,lossCerts3].getD t []

end Lean214.Numeric

/- Source module: NumericSignatures. -/

/-! The high-row bound is an affine certificate for a one-dimensional integer problem.
Only the sum of the outdegrees is needed. This avoids enumerating tournaments or
using a degree-sequence characterization. -/
namespace Lean214.Numeric

/-- `tri n` is the number of unordered pairs of `n` distinct vertices. -/
def tri (n : Nat) : Nat := n*(n-1)/2

/-- A high-row charge net of any low-tier contribution already reserved for it. -/
structure WeightedHead where
  degree : Nat
  surplus : Int
  deriving Inhabited, Repr

def totalDegree (s : List WeightedHead) : Int := (s.map fun v => (v.degree : Int)).sum
def totalSurplus (s : List WeightedHead) : Int := (s.map WeightedHead.surplus).sum

/-- Summing the affine price inequalities preserves the single shared slope. -/
theorem sum_affine (s : List WeightedHead) (den slope intercept : Int)
    (h : ∀ v ∈ s, den*v.surplus ≤ intercept + slope*(v.degree : Int)) :
    den * totalSurplus s ≤ (s.length : Int)*intercept + slope*totalDegree s := by
  induction s with
  | nil => simp [totalSurplus, totalDegree]
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [totalSurplus, totalDegree, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
      Int.mul_add, Int.one_mul] at *
    omega

/-- The certificate is allowed to round its rational upper bound down. The strict
inequality at `limit+1` proves the asserted integral bound. -/
theorem affine_tournament_bound (guards own : List WeightedHead)
    (den : Nat) (slope cG cP base limit : Int) (hd : 0 < den)
    (hg : ∀ v ∈ guards, (den : Int)*v.surplus ≤ cG + slope*(v.degree : Int))
    (hp : ∀ v ∈ own, (den : Int)*v.surplus ≤ cP + slope*(v.degree : Int))
    (ht : totalDegree guards + totalDegree own = (tri (guards.length + own.length) : Int))
    (hv : (den : Int)*base + slope*(tri (guards.length + own.length) : Int) +
      (guards.length : Int)*cG + (own.length : Int)*cP < (den : Int)*(limit+1)) :
    base + totalSurplus guards + totalSurplus own ≤ limit := by
  have A := sum_affine guards (den : Int) slope cG hg
  have B := sum_affine own (den : Int) slope cP hp
  rw [← ht, Int.mul_add] at hv
  have hscaled : (den : Int)*(base+totalSurplus guards+totalSurplus own) < (den : Int)*(limit+1) := by
    simp only [Int.mul_add] at hv ⊢
    omega
  by_cases hn : base + totalSurplus guards + totalSurplus own ≤ limit
  · exact hn
  have hd' : (0 : Int) ≤ den := by omega
  have hrev := Int.mul_le_mul_of_nonneg_left (show limit+1 ≤ base+totalSurplus guards+totalSurplus own by omega) hd'
  omega

end Lean214.Numeric

/- Source module: Numeric. -/

/-! Finite checker for the four paired stages. Each output coordinate has a
specified weaker/stronger pair of levels contained in its interval. Ordinary
high-row configurations are bounded by the affine inequalities in
`NumericSignatures`; all data, including slopes and intercepts, are untrusted. -/
namespace Lean214.Numeric

def allN (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

theorem of_allN {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

def maxN (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun a i => max a (f i)) 0

theorem le_foldMax {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    a ≤ xs.foldl (fun s x => max s (f x)) a ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun s x => max s (f x)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hb, hx⟩ := ih (max a (f x))
    simp only [List.foldl_cons, List.mem_cons]
    constructor
    · exact Nat.le_trans (Nat.le_max_left ..) hb
    · intro y hy
      rcases hy with heq | hs
      · subst y; exact Nat.le_trans (Nat.le_max_right ..) hb
      · exact hx y hs

theorem le_maxN {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ maxN n f :=
  (le_foldMax (List.range n) f 0).2 i (List.mem_range.mpr hi)

def Profile.tail (p : Profile) (a t : Nat) : Nat :=
  maxN (22-t) (fun s => p.down a (t+s))

def Entry.accepts (e : Entry) (d x y : Nat) : Bool :=
  d ≤ e.quota && e.lo d ≤ min x y && e.hi d ≤ max x y

def Entry.need (e : Entry) (d mate : Nat) : Nat :=
  if e.hi d ≤ mate then e.lo d else if e.lo d ≤ mate then e.hi d else 22

/-- Zero means that the own sockets cannot accept. Otherwise `capacity1-1` is
    the greatest attainable failure count. -/
def Entry.capacity1 (e : Entry) (x y : Nat) : Nat :=
  maxN (e.quota+1) fun d => if e.accepts d x y then d+1 else 0

/-- Witness loss check for a specific sorted pair of own-child ranks. `cnext`
    restricts the old rank to the exact shell when supplied. -/
def lossAt (p : Profile) (a c : Entry) (cnext : Option Entry) (x y : Nat) : Nat :=
  let cap := c.capacity1 x y
  if cap = 0 || cnext.any (fun e => e.guard == c.guard && cap ≤ e.capacity1 x y) then 0 else
  let d := cap-1
  let owns := p.down (a.need d y) x + p.down (a.need d x) y
  owns + (if a.capacity1 x y == cap then (3014-d)*p.up c.guard a.guard else 0)

def lossOK (t : Nat) (code bound : Nat) : Bool :=
  let i := code/2/22; let j := code/2%22
  let p := pAt t; let a := entry t i; let c := entry t j
  let next := if code%2==1 then some (entry t (j+1)) else none
  allN 22 fun x => allN (22-x) fun off => lossAt p a c next x (x+off) ≤ bound

/-- Prices of the two independent own-socket promotions and the two candidate
    downward hits. Low rows are treated separately in the aggregate charge. -/
structure LocalHead where
  isGuard : Bool
  rise : Nat
  drop1 : Nat
  drop2 : Nat

def localHead (p : Profile) (a c : Entry) (x y d : Nat) : Option LocalHead :=
  if x < c.guard || a.accepts d x y then none else
  let pos := d ≤ c.quota && !(c.accepts d x y) && c.lo d ≤ y
  let guard := 0 < d && c.accepts (d-1) x y
  if !pos && !guard then none else
  let promote := fun own mate =>
    let dest := c.need d mate
    if pos && own < dest && dest < 22 then p.up (own+1) dest else 0
  some ⟨guard, promote x y + promote y x,
    if a.guard ≤ x then p.down c.guard x else 0,
    if a.guard ≤ y then p.down c.guard y else 0⟩

def LocalHead.fee (v : LocalHead) (h : Nat) : Nat :=
  v.rise + (if h=0 then 0 else if h=1 then max v.drop1 v.drop2 else v.drop1 + v.drop2)

/-- A negative charge means that no admissible own-rank pair yields this token. -/
def GainCert.charge (z : GainCert) (q : Nat) (b : Bool) (d h : Nat) : Int :=
  signedAt z.charges 82 (((if b then q+2 else 0)+d)*3+h)

def chargeOK (p : Profile) (a c : Entry) (z : GainCert) : Bool :=
  allN (22-c.guard) fun ix =>
    let x := c.guard+ix
    allN (22-x) fun iy => allN (c.quota+2) fun d =>
      match localHead p a c x (x+iy) d with
      | none => true
      | some v => allN 3 fun h => (v.fee h : Int) ≤ z.charge c.quota v.isGuard d h

/-- A selected low contribution is subtracted at each high head of grade ≤q. -/
def lowFee (p : Profile) (c : Entry) (d : Nat) : Nat :=
  if d ≤ c.quota then p.up c.guard (c.lo d) else 0

def lowBase (p : Profile) (c : Entry) : Nat :=
  14*(lowFee p c 0 + 2*((List.range c.quota).map fun d => lowFee p c (d+1)).sum)

def hitCap (m u o : Nat) (isGuard : Bool) : Nat :=
  min 2 (min (m-(if isGuard then 1 else 0)) (m+u-1-o))

def surplus (p : Profile) (c : Entry) (external : Nat) (z : GainCert)
    (m u o d : Nat) (isGuard : Bool) : Int :=
  z.charge c.quota isGuard d (hitCap m u o isGuard) +
    (if isGuard then ((d-o)*external : Nat) else 0 : Nat) - (lowFee p c d : Int)

def feasibleShape (q m u : Nat) : Bool := m+u ≤ 2*q+3 && tri (m+u) ≤ m*(q+1)+u*q

def priceIndex (q m u : Nat) := m*(2*q+2)+u

/-- Check the shared linear price at every admissible per-vertex outgoing degree
    and every actual failure count. -/
def priceSide (p : Profile) (c : Entry) (external : Nat) (z : GainCert) (m u : Nat)
    (isGuard : Bool) (den : Nat) (slope intercept : Int) : Bool :=
  if (if isGuard then m else u)=0 then true else
  allN (min (m+u-1) (c.quota+(if isGuard then 1 else 0))+1) fun o =>
    let h := hitCap m u o isGuard
    allN (c.quota+2-o) fun k =>
      let d := o+k
      z.charge c.quota isGuard d h < 0 ||
        (den : Int)*surplus p c external z m u o d isGuard ≤ intercept+slope*(o : Int)

def priceOK (p : Profile) (c : Entry) (external base : Nat) (z : GainCert) (m u : Nat) : Bool :=
  if !feasibleShape c.quota m u then true else
  let ix := priceIndex c.quota m u
  let den := fieldAt z.slopeDen 3 ix; let slope := signedAt z.slopeNum 84 ix
  let cG := signedAt z.cGuard 156 ix; let cP := signedAt z.cOwn 156 ix
  0 < den && priceSide p c external z m u true den slope cG &&
    priceSide p c external z m u false den slope cP &&
    (den : Int)*(base : Int) + slope*(tri (m+u) : Int) + (m : Int)*cG + (u : Int)*cP <
      (den : Int)*((z.bound : Int)+1)

def ordinaryOK (p : Profile) (a c : Entry) (z : GainCert) : Bool :=
  let ext := p.tail c.guard a.guard; let base := lowBase p c
  chargeOK p a c z &&
  (allN c.quota fun d => lowFee p c (d+1) ≤ lowFee p c d) &&
  allN (2*c.quota+4) fun m => allN (2*c.quota+2) fun u => priceOK p c ext base z m u

def uniformValue (p : Profile) (a c : Entry) (m u : Nat) : Nat :=
  let low := p.up c.guard (c.lo 0)
  let high := if c.guard < a.lo 0 then p.up (a.lo 0) (c.lo 0) else 0
  let b := tri m
  u*high + (14*(2*c.quota+1)-u)*low + ((c.quota+1)*m-b)*p.tail c.guard a.guard +
    min b (2*m)*p.tail c.guard (c.lo 0)

def uniformOK (p : Profile) (a c : Entry) (bound : Nat) : Bool :=
  let q := c.quota
  allN (a.quota+1) (fun d => a.lo d == a.lo 0 && a.hi d == a.lo 0) &&
  allN (c.quota+1) (fun d => c.lo d == c.lo 0 && c.hi d == c.lo 0) &&
  allN (2*q+4) fun m => allN (2*q+2) fun u =>
    (m > 0 && a.quota != q) || (u > 0 && c.guard == a.lo 0) ||
    tri (m+u) > m*(q+1)+u*q || uniformValue p a c m u ≤ bound

def gainOK (t code : Nat) (z : GainCert) : Bool :=
  let p := pAt t; let a := entry t (code/22); let c := entry t (code%22)
  if c.quota ≥ 4 then uniformOK p a c z.bound else ordinaryOK p a c z

/-- The stored witness pairs are in the queried interval and dominate the output
    bound. An exact loss shell must have the queried upper endpoint. -/
def witnessesOK (t : Nat) : Bool :=
  let p := pAt (t+1)
  allN 22 fun i => allN (22-i) fun off =>
    let j := i+off; let ix := pairIndex i j
    let gw := fieldAt (gainWitness.getD t 0) 10 ix
    let lw := fieldAt (lossWitness.getD t 0) 10 ix
    let ga := gw/22; let gc := gw%22; let la := lw/2/22; let lc := lw/2%22
    i ≤ ga && ga ≤ gc && gc ≤ j && i ≤ la && la ≤ lc && lc ≤ j &&
    (lw%2==0 || (lc==j && j+1<22)) &&
    (gainCerts t).any (fun v => v.1==gw && v.2.bound ≤ p.up i j) &&
    (lossCerts t).any (fun v => v.1==lw && v.2 ≤ p.down i j)

def resetOK : Bool := allN 22 fun i => allN (22-i) fun off =>
  let j := i+off
  1 ≤ (pAt 0).up i j && (if j=21 then 1 else 0) ≤ (pAt 0).down i j &&
  (pAt 4).up i j ≤ 11582027*(pAt 0).up i j &&
  (pAt 4).down i j ≤ 11582027*(pAt 0).down i j

def stageOK (t : Nat) : Bool :=
  (gainCerts t).all (fun c => gainOK t c.1 c.2) &&
  (lossCerts t).all (fun c => lossOK t c.1 c.2) && witnessesOK t

/-- For an actual high head presented as a sorted pair, the checked charge
    table majorizes its local charge, with a prescribed number of incoming hits. -/
theorem chargeOK_bound {p : Profile} {a c : Entry} {z : GainCert}
    (chk : chargeOK p a c z = true) {x y d h : Nat} {v : LocalHead}
    (hx : c.guard ≤ x) (hxy : x ≤ y) (hy : y < 22) (hd : d ≤ c.quota+1) (hh : h < 3)
    (hv : localHead p a c x y d = some v) :
    (v.fee h : Int) ≤ z.charge c.quota v.isGuard d h := by
  unfold chargeOK at chk
  have s := of_allN chk (i := x-c.guard) (by omega)
  have ex : c.guard + (x-c.guard) = x := by omega
  dsimp only at s
  rw [ex] at s
  have t := of_allN s (i := y-x) (by omega)
  have u := of_allN t (i := d) (by omega)
  have ey : x+(y-x)=y := by omega
  simp only [ey, hv] at u
  exact of_decide_eq_true (of_allN u hh)

/-- Each loss witness bounds all attainable sorted own-rank pairs. -/
theorem lossOK_bound {t code bound x y : Nat} (chk : lossOK t code bound = true)
    (hxy : x ≤ y) (hy : y < 22) :
    lossAt (pAt t) (entry t (code/2/22)) (entry t (code/2%22))
      (if code%2==1 then some (entry t (code/2%22+1)) else none) x y ≤ bound := by
  unfold lossOK at chk
  have u := of_allN chk (i := x) (by omega)
  have v := of_allN u (i := y-x) (by omega)
  simpa only [show x+(y-x)=y by omega] using of_decide_eq_true v

/-- Exposes the finite uniform-case inequality just at the actual counts. -/
theorem uniformOK_bound {p : Profile} {a c : Entry} {bound m u : Nat}
    (chk : uniformOK p a c bound = true) (hm : m < 2*c.quota+4) (hu : u < 2*c.quota+2)
    (hq : 0 < m → a.quota=c.quota) (hg : 0 < u → c.guard ≠ a.lo 0)
    (hdeg : tri (m+u) ≤ m*(c.quota+1)+u*c.quota) : uniformValue p a c m u ≤ bound := by
  unfold uniformOK at chk
  simp only [Bool.and_eq_true] at chk
  have v := of_allN (of_allN chk.2 hm) hu
  by_cases hm0 : 0 < m <;> by_cases hu0 : 0 < u <;>
    simp_all [Nat.not_lt_of_ge hdeg]

/-- The arena supplies one token per high row. Degrees count only arcs joining
    two high rows; failures also count tested sockets outside that tournament. -/
structure HeadToken where
  degree : Nat
  failures : Nat
  deriving Inhabited, Repr

def HeadToken.Fits (v : HeadToken) (c : Entry) (z : GainCert) (m u : Nat) (b : Bool) : Prop :=
  v.degree ≤ m+u-1 ∧ v.degree ≤ c.quota+(if b then 1 else 0) ∧ v.degree ≤ v.failures ∧
  v.failures ≤ c.quota+1 ∧ 0 ≤ z.charge c.quota b v.failures (hitCap m u v.degree b)

def HeadToken.weighted (v : HeadToken) (p : Profile) (c : Entry) (external : Nat)
    (z : GainCert) (m u : Nat) (b : Bool) : WeightedHead :=
  ⟨v.degree, surplus p c external z m u v.degree v.failures b⟩

theorem priceSide_bound {p : Profile} {c : Entry} {external : Nat} {z : GainCert} {m u : Nat}
    {b : Bool} {den : Nat} {slope intercept : Int}
    (chk : priceSide p c external z m u b den slope intercept = true)
    (hn : (if b then m else u) ≠ 0) {v : HeadToken} (fit : v.Fits c z m u b) :
    (den : Int)*(v.weighted p c external z m u b).surplus ≤ intercept+slope*(v.degree : Int) := by
  obtain ⟨hnv, hqv, hdv, hqd, hcharge⟩ := fit
  unfold priceSide at chk
  rw [if_neg hn] at chk
  have hmin : v.degree ≤ min (m+u-1) (c.quota+(if b then 1 else 0)) := Nat.le_min.mpr ⟨hnv,hqv⟩
  have hs := of_allN chk (i := v.degree) (by omega)
  have h := of_allN hs (i := v.failures-v.degree) (by omega)
  dsimp only at h
  have heq : v.degree+(v.failures-v.degree)=v.failures := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

/-- Soundness of one of the linear certificates for a small high-row tournament.
    The two lists may have arbitrary ordering, and no enumeration of tournaments
    or candidate score sequences is assumed. -/
theorem ordinary_bound {p : Profile} {a c : Entry} {z : GainCert}
    (chk : ordinaryOK p a c z = true) (gs ps : List HeadToken)
    (hm : gs.length < 2*c.quota+4) (hu : ps.length < 2*c.quota+2)
    (shape : feasibleShape c.quota gs.length ps.length = true)
    (gfit : ∀ v ∈ gs, v.Fits c z gs.length ps.length true)
    (pfit : ∀ v ∈ ps, v.Fits c z gs.length ps.length false)
    (ht : ((gs.map (fun t => (t.degree : Int))).sum + (ps.map (fun t => (t.degree : Int))).sum) =
      (tri (gs.length+ps.length) : Int)) :
    (lowBase p c : Int) +
      totalSurplus (gs.map fun v => v.weighted p c (p.tail c.guard a.guard) z gs.length ps.length true) +
      totalSurplus (ps.map fun v => v.weighted p c (p.tail c.guard a.guard) z gs.length ps.length false) ≤
    (z.bound : Int) := by
  unfold ordinaryOK at chk
  simp only [Bool.and_eq_true] at chk
  have target := of_allN (of_allN chk.2 hm) hu
  unfold priceOK at target
  simp only [shape, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at target
  let ext := p.tail c.guard a.guard
  let ix := priceIndex c.quota gs.length ps.length
  let scale := fieldAt z.slopeDen 3 ix
  let priceSlope := signedAt z.slopeNum 84 ix
  let gcap := signedAt z.cGuard 156 ix
  let pcap := signedAt z.cOwn 156 ix
  let gw := fun v : HeadToken => v.weighted p c ext z gs.length ps.length true
  let pw := fun v : HeadToken => v.weighted p c ext z gs.length ps.length false
  apply affine_tournament_bound (gs.map gw) (ps.map pw) scale priceSlope gcap pcap
  · exact target.1.1.1
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    apply priceSide_bound target.1.1.2 _ (gfit w hw)
    intro he
    have hnil : gs = [] := List.length_eq_zero_iff.mp he
    simp [hnil] at hw
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    apply priceSide_bound target.1.2 _ (pfit w hw)
    intro he
    have hnil : ps = [] := List.length_eq_zero_iff.mp he
    simp [hnil] at hw
  · simpa [totalDegree, gw, pw, HeadToken.weighted, Function.comp_def] using ht
  · simpa [gw, pw, scale, priceSlope, gcap, pcap, ix] using target.2

end Lean214.Numeric

/- Source module: Assemble. -/

namespace Lean214

open Numeric

/-- Bounds for only the raw gain and loss cases selected by the numerical verifier.
The output profiles and their interval closures follow from these cases. -/
structure RawStageBounds (a : Arena 6015) (recipe : ℕ → Fin 22 → RowSpec) : Prop where
  rise : ∀ d C code cert,
    (code, cert) ∈ gainCerts (d % 4) →
    (code / 22 ≤ code % 22) → code % 22 < 22 →
    BoundsProfile 22 (rankAt a recipe d)
      (fun i j => C * (pAt (d % 4)).up i j) (fun i j => C * (pAt (d % 4)).down i j) →
    ∀ x, rankAt a recipe (d + 1) x < code / 22 + 1 →
      (rising (rankAt a recipe (d + 1)) x (code % 22)).card ≤ C * cert.bound
  fall : ∀ d C code amount,
    (code, amount) ∈ lossCerts (d % 4) →
    code / 2 / 22 ≤ code / 2 % 22 → code / 2 % 22 < 22 →
    (code % 2 = 1 → code / 2 % 22 + 1 < 22) →
    BoundsProfile 22 (rankAt a recipe d)
      (fun i j => C * (pAt (d % 4)).up i j) (fun i j => C * (pAt (d % 4)).down i j) →
    ∀ x, code / 2 % 22 + 1 ≤ rankAt a recipe (d + 1) x →
      (code % 2 = 1 → rankAt a recipe (d + 1) x = code / 2 % 22 + 1) →
      (falling (rankAt a recipe (d + 1)) x (code / 2 / 22)).card ≤ C * amount

private theorem witness_parts {t i j : ℕ} (chk : witnessesOK t = true)
    (hij : i ≤ j) (hj : j < 22) :
    ∃ g z l v,
      i ≤ g/22 ∧ g/22 ≤ g%22 ∧ g%22 ≤ j ∧ (g,z) ∈ gainCerts t ∧ z.bound ≤ (pAt (t+1)).up i j ∧
      i ≤ l/2/22 ∧ l/2/22 ≤ l/2%22 ∧ l/2%22 ≤ j ∧ (l,v) ∈ lossCerts t ∧
      v ≤ (pAt (t+1)).down i j ∧ (l%2 = 1 → l/2%22 = j ∧ j+1 < 22) := by
  unfold witnessesOK at chk
  have h := of_allN (of_allN chk (show i < 22 by omega)) (show j-i < 22-i by omega)
  let g := fieldAt (gainWitness.getD t 0) 10 (pairIndex i j)
  let l := fieldAt (lossWitness.getD t 0) 10 (pairIndex i j)
  dsimp only at h
  rw [show i+(j-i) = j by omega] at h
  change (decide (i ≤ g/22) && decide (g/22 ≤ g%22) && decide (g%22 ≤ j) &&
    decide (i ≤ l/2/22) && decide (l/2/22 ≤ l/2%22) && decide (l/2%22 ≤ j) &&
    (l%2 == 0 || (l/2%22 == j && decide (j+1 < 22))) &&
    (gainCerts t).any (fun x => x.1 == g && decide (x.2.bound ≤ (pAt (t+1)).up i j)) &&
    (lossCerts t).any (fun x => x.1 == l && decide (x.2 ≤ (pAt (t+1)).down i j))) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hig, hgg⟩, hgj⟩, hil⟩, hll⟩, hlj⟩, hlevel⟩,
    ⟨⟨g', z⟩, hg', heqg, hbndg⟩⟩, ⟨⟨l',v⟩,hl',heql,hbndl⟩⟩
  dsimp at heqg heql hbndg hbndl
  subst g'
  subst l'
  exact ⟨g,z,l,v,hig,hgg,hgj,hg',hbndg,hil,hll,hlj,hl',hbndl, by
    intro odd
    rcases hlevel with even | same
    · omega
    · exact same⟩

theorem RawStageBounds.step {a : Arena 6015} {recipe : ℕ → Fin 22 → RowSpec}
    (raw : RawStageBounds a recipe) (selected : ∀ t < 4, witnessesOK t = true)
    (d C : ℕ)
    (before : BoundsProfile 22 (rankAt a recipe d)
      (fun i j => C * (pAt (d % 4)).up i j) (fun i j => C * (pAt (d % 4)).down i j)) :
    BoundsProfile 22 (rankAt a recipe (d+1))
      (fun i j => C * (pAt (d % 4 + 1)).up i j) (fun i j => C * (pAt (d % 4 + 1)).down i j) := by
  let t := d % 4
  have ht : t < 4 := Nat.mod_lt _ (by decide)
  constructor
  · intro x i j hij hj hx
    obtain ⟨g,z,_,_,hig,hgg,hgj,hg,zb,_⟩ := witness_parts (selected t ht) hij hj
    have weak : rankAt a recipe (d+1) x < g/22+1 := by omega
    exact (Finset.card_le_card (rising_antitone _ x hgj)).trans
      ((raw.rise d C g z hg hgg (hgj.trans_lt hj) before x weak).trans (Nat.mul_le_mul_left C zb))
  · intro x i j hij hj hx
    obtain ⟨_,_,l,v,_,_,_,_,_,hil,hll,hlj,hl,bv,hodd⟩ :=
      witness_parts (selected t ht) hij hj
    have strong : l/2%22+1 ≤ rankAt a recipe (d+1) x := by omega
    have shell (odd : l%2 = 1) : rankAt a recipe (d+1) x = l/2%22+1 := by
      rw [hx, (hodd odd).1]
    exact (Finset.card_le_card (falling_monotone _ x hil)).trans
      ((raw.fall d C l v hl hll (hlj.trans_lt hj) (fun odd => by rw [(hodd odd).1]; exact (hodd odd).2) before x
        strong shell).trans (Nat.mul_le_mul_left C bv))

end Lean214

/- Source module: Exponent. -/

namespace Lean214

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The integer comparison witnessing the strict rate gap. -/
theorem strict_power_gap :
    11582027 ^ (764 : ℕ) < (6015 ^ (4 : ℕ)) ^ (357 : ℕ) := by
  decide +kernel

/-- The constant in the sensitivity estimate is absorbed at a sufficiently
large depth. This statement also records divergence of sensitivity explicitly. -/
theorem gap_from_periodic_bounds (s bs : ℕ → ℕ) (C : ℕ)
    (hlower : ∀ m, 16 ^ m ≤ s m)
    (hupper : ∀ m, s m ≤ C * 11582027 ^ m)
    (hblock : ∀ m, (6015 ^ 4) ^ m ≤ bs m)
    (S : ℕ) (hS : 2 ≤ S) :
    ∃ m, S ≤ s m ∧ (s m : ℝ) ^ (2.14001 : ℝ) ≤ (bs m : ℝ) := by
  let r : ℝ := (11582027 : ℝ) ^ (764 : ℕ)
  let b : ℝ := ((6015 : ℝ) ^ (4 : ℕ)) ^ (357 : ℕ)
  have rpos : 0 < r := by positivity
  have hrb : r < b := by
    change (11582027 : ℝ) ^ (764 : ℕ) < ((6015 : ℝ) ^ (4 : ℕ)) ^ (357 : ℕ)
    exact_mod_cast strict_power_gap
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((C : ℝ) ^ (764 : ℕ)) hratio
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (S : ℝ) (show 1 < (16 : ℝ) by norm_num)
  let m := max M N
  have habsorb : (C : ℝ) ^ (764 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le (le_max_left _ _))
  have hv : (C : ℝ) ^ (764 : ℕ) * r ^ m ≤ b ^ m := by
    exact (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hm : S ≤ s m := by
    have L : (S : ℝ) ≤ (16 : ℝ) ^ m :=
      hN.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    exact le_trans (by exact_mod_cast L) (hlower m)
  have hs1 : 1 ≤ (s m : ℝ) :=
    le_trans (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) (by exact_mod_cast hS.trans hm)
  have hs : (s m : ℝ) ≤ (C : ℝ) * (11582027 : ℝ) ^ m := by exact_mod_cast hupper m
  have hb : ((6015 : ℝ) ^ (4 : ℕ)) ^ m ≤ (bs m : ℝ) := by exact_mod_cast hblock m
  have hp : (s m : ℝ) ^ (764 : ℕ) ≤ (bs m : ℝ) ^ (357 : ℕ) := by
    calc
      (s m : ℝ) ^ (764 : ℕ) ≤ ((C : ℝ) * (11582027 : ℝ) ^ m) ^ (764 : ℕ) := by
        gcongr
      _ = (C : ℝ) ^ (764 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 764, pow_mul]
      _ ≤ b ^ m := hv
      _ = (((6015 : ℝ) ^ (4 : ℕ)) ^ m) ^ (357 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 357 m, pow_mul]
      _ ≤ (bs m : ℝ) ^ (357 : ℕ) := by gcongr
  have hx : (s m : ℝ) ^ ((764 : ℝ) / 357) ≤ (bs m : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (s m : ℝ) ^ (764 : ℕ))
      hp (by positivity : 0 ≤ ((357 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide : (357 : ℕ) ≠ 0)] at h
    simpa only [← Real.rpow_natCast_mul (by positivity : 0 ≤ (s m : ℝ)),
      div_eq_mul_inv, Nat.cast_ofNat] using h
  exact ⟨m, hm, (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)).trans hx⟩

end Lean214

/- Source module: Reindex. -/

namespace Lean214

/-- Change the coordinate type of a Boolean function by an equivalence. -/
def reindex {I J : Type} (e : I ≃ J) (f : (I → Bool) → Bool) : (J → Bool) → Bool :=
  fun y => f (y ∘ e)

theorem flip_map {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (y : J → Bool) (A : Finset I) :
    flip y (A.map e.toEmbedding) ∘ e = flip (y ∘ e) A := by
  funext i
  simp [flip, Function.comp_def]

theorem sensitivityAt_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → Bool) → Bool) (y : J → Bool) :
    sensitivityAt (reindex e f) y = sensitivityAt f (y ∘ e) := by
  classical
  have hf : ∀ i, reindex e f (flip y {e i}) = f (flip (y ∘ e) {i}) := by
    intro i
    simpa [reindex] using congrArg f (flip_map e y {i})
  unfold sensitivityAt
  rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.toEmbedding_apply]
  rw [hf]
  rfl

theorem sensitivity_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → Bool) → Bool) :
    sensitivity (reindex e f) = sensitivity f := by
  classical
  unfold sensitivity
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun y _ => ?_
    rw [sensitivityAt_reindex]
    exact Finset.le_sup (Finset.mem_univ (y ∘ e))
  · refine Finset.sup_le_iff.mpr fun x _ => ?_
    have h := Finset.le_sup
      (s := Finset.univ) (f := sensitivityAt (reindex e f))
      (Finset.mem_univ (x ∘ e.symm))
    rw [sensitivityAt_reindex] at h
    simpa [Function.comp_def] using h

theorem blockSensitivity_reindex_ge {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ blockSensitivity (reindex e f) := by
  classical
  unfold blockSensitivity
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  let y : J → Bool := x ∘ e.symm
  have hxy : y ∘ e = x := by funext i; simp [y]
  have h : blockSensitivityAt (reindex e f) y ≤
      Finset.univ.sup (blockSensitivityAt (reindex e f)) :=
    Finset.le_sup (Finset.mem_univ y)
  apply le_trans _ h
  unfold blockSensitivityAt
  refine Finset.sup_le_iff.mpr fun blocks _ => ?_
  split
  next good =>
    let em : Finset I ↪ Finset J :=
      ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
    let mapped := blocks.map em
    have hmapped : (∀ A ∈ mapped, ∀ B ∈ mapped, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ mapped, B.Nonempty ∧ reindex e f (flip y B) ≠ reindex e f y) := by
      constructor
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        apply (Finset.disjoint_map e.toEmbedding).mpr
        exact good.1 A' hA' B' hB' (fun h => hne (congrArg em h))
      · intro B hB
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨ne, diff⟩ := good.2 B' hB'
        refine ⟨ne.map, ?_⟩
        simpa [em, reindex, flip_map, hxy] using diff
    have hcount := Finset.le_sup
      (s := (Finset.univ : Finset (Finset (Finset J))))
      (f := fun sets => if (∀ A ∈ sets, ∀ B ∈ sets, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ sets, B.Nonempty ∧ reindex e f (flip y B) ≠ reindex e f y)
        then sets.card else 0) (Finset.mem_univ mapped)
    simpa only [if_pos hmapped, mapped, Finset.card_map] using hcount
  next => exact Nat.zero_le _

end Lean214

/- Source module: CampaignBridge. -/

namespace Lean214

private theorem flip_campaign {I : Type} [DecidableEq I] (x : I → Bool) (A : Finset I) :
    OAI.Paper320.flip x A = flip x A := by
  funext i
  by_cases h : i ∈ A <;> simp [OAI.Paper320.flip, flip, h]

theorem sensitivity_campaign {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) :
    OAI.Paper320.sensitivity f = sensitivity f := by
  classical
  unfold OAI.Paper320.sensitivity sensitivity
  refine Finset.sup_congr (by ext; simp) ?_
  intro x _
  unfold OAI.Paper320.sensitivityAt sensitivityAt
  simp only [flip_campaign]

theorem blockSensitivity_campaign {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : OAI.Paper320.blockSensitivity f = blockSensitivity f := by
  classical
  unfold OAI.Paper320.blockSensitivity blockSensitivity
  refine Finset.sup_congr (by ext; simp) ?_
  intro x _
  unfold OAI.Paper320.blockSensitivityAt blockSensitivityAt
  refine Finset.sup_congr (by ext; simp) ?_
  intro C _
  simp only [flip_campaign]

end Lean214

/- Source module: Endpoint. -/

namespace Lean214

/-- A certificate presents four successive profiles for one period. The
transfer obligation is stated for the actual Boolean family at arbitrary
depth and scale, so recurrence arithmetic alone cannot imply the conclusion. -/
structure FourStageCertificate (a : Arena 6015) (recipes : ℕ → Fin 22 → RowSpec) where
  up : ℕ → ℕ → ℕ → ℕ
  down : ℕ → ℕ → ℕ → ℕ
  valid : ∀ d j, BlockValid (k := 22) (recipes d j)
  seedUp : ∀ i j, i ≤ j → j < 22 → 1 ≤ up 0 i j
  seedDown : ∀ i, i < 22 → 1 ≤ down 0 i 21
  step : ∀ d c,
    BoundsProfile 22 (rankAt a recipes d)
      (fun i j => c * up (d % 4) i j) (fun i j => c * down (d % 4) i j) →
    BoundsProfile 22 (rankAt a recipes (d + 1))
      (fun i j => c * up (d % 4 + 1) i j) (fun i j => c * down (d % 4 + 1) i j)
  resetUp : ∀ i j, i ≤ j → j < 22 → up 4 i j ≤ 11582027 * up 0 i j
  resetDown : ∀ i j, i ≤ j → j < 22 → down 4 i j ≤ 11582027 * down 0 i j

theorem FourStageCertificate.bounds_at_period {a : Arena 6015}
    {recipes : ℕ → Fin 22 → RowSpec} (cert : FourStageCertificate a recipes) (m : ℕ) :
    BoundsProfile 22 (rankAt a recipes (4 * m))
      (fun i j => 11582027 ^ m * cert.up 0 i j)
      (fun i j => 11582027 ^ m * cert.down 0 i j) := by
  induction m with
  | zero =>
    simpa using BoundsProfile.of_base a recipes cert.seedUp (by simpa using cert.seedDown)
  | succ m ih =>
    let c := 11582027 ^ m
    have mod0 : (4 * m) % 4 = 0 := by omega
    have mod1 : (4 * m + 1) % 4 = 1 := by omega
    have mod2 : (4 * m + 2) % 4 = 2 := by omega
    have mod3 : (4 * m + 3) % 4 = 3 := by omega
    have h0 := cert.step (4*m) c
    rw [mod0] at h0
    have h1 := cert.step (4*m+1) c
    rw [mod1] at h1
    have h2 := cert.step (4*m+2) c
    rw [mod2] at h2
    have h3 := cert.step (4*m+3) c
    rw [mod3] at h3
    have res := h3 (h2 (h1 (h0 ih)))
    have up : ∀ i j, i ≤ j → j < 22 →
        c * cert.up 4 i j ≤ 11582027 ^ (m + 1) * cert.up 0 i j := by
      intro i j hi hj
      simpa [c, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left c (cert.resetUp i j hi hj)
    have down : ∀ i j, i ≤ j → j < 22 →
        c * cert.down 4 i j ≤ 11582027 ^ (m + 1) * cert.down 0 i j := by
      intro i j hi hj
      simpa [c, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left c (cert.resetDown i j hi hj)
    have eq : 4*m+3+1 = 4 * (m+1) := by omega
    rw [← eq]
    exact res.mono up down

def FourStageCertificate.prefactor {a : Arena 6015} {recipes : ℕ → Fin 22 → RowSpec}
    (c : FourStageCertificate a recipes) : ℕ :=
  max (c.up 0 0 0) ((Finset.range 22).sup (c.down 0 0))

theorem FourStageCertificate.sensitivity_upper {a : Arena 6015}
    {recipes : ℕ → Fin 22 → RowSpec} (cert : FourStageCertificate a recipes) (m : ℕ) :
    sensitivity (stageFunction a recipes (4*m)) ≤ cert.prefactor * 11582027 ^ m := by
  have hu : 11582027 ^ m * cert.up 0 0 0 ≤ cert.prefactor * 11582027 ^ m := by
    rw [Nat.mul_comm cert.prefactor]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  have hd : ∀ j < 22, 11582027 ^ m * cert.down 0 0 j ≤ cert.prefactor * 11582027 ^ m := by
    intro j hj
    have hb : cert.down 0 0 j ≤ (Finset.range 22).sup (cert.down 0 0) :=
      Finset.le_sup (f := cert.down 0 0) (Finset.mem_range.mpr hj)
    rw [Nat.mul_comm cert.prefactor]
    exact Nat.mul_le_mul_left _ (hb.trans (le_max_right _ _))
  exact BoundsProfile.stageFunction_le (cert.bounds_at_period m) (by decide : 0 < 22) hu hd

/-- The final campaign statement follows from a sound periodic certificate. -/
theorem achieve_of_certificate {a : Arena 6015} {recipes : ℕ → Fin 22 → RowSpec}
    (cert : FourStageCertificate a recipes) :
    SensitivityCampaign.AchievesExponent (2.14001 : ℝ) := by
  intro ε εpos S hS
  let s := fun m => sensitivity (stageFunction a recipes (4*m))
  let bs := fun m => blockSensitivity (stageFunction a recipes (4*m))
  let C := cert.prefactor
  have sl : ∀ m, 16 ^ m ≤ s m := by
    intro m
    have h := stageFunction_sensitivity a recipes cert.valid (by decide) (by decide) (4*m)
    change 16 ^ m ≤ sensitivity (stageFunction a recipes (4*m))
    rw [show (16 : ℕ) = 2 ^ (4 : ℕ) by decide, ← pow_mul]
    exact h
  have bl : ∀ m, (6015 ^ 4) ^ m ≤ bs m := by
    intro m
    rw [← pow_mul]
    exact stageFunction_blockSensitivity a recipes cert.valid (by decide) (4*m)
  obtain ⟨m, hm, hx⟩ := gap_from_periodic_bounds s bs C sl cert.sensitivity_upper bl S hS
  let e := Fintype.equivFin (Coord 6015 (4*m))
  let f := reindex e (stageFunction a recipes (4*m))
  have hs_eq : sensitivity f = s m := sensitivity_reindex _ _
  have hb_ge : bs m ≤ blockSensitivity f := blockSensitivity_reindex_ge _ _
  have hs : S ≤ sensitivity f := hs_eq.symm ▸ hm
  have hbase : 1 ≤ (sensitivity f : ℝ) := by exact_mod_cast (show 1 ≤ sensitivity f by omega)
  have hex : (sensitivity f : ℝ) ^ (2.14001 : ℝ) ≤ (blockSensitivity f : ℝ) := by
    rw [hs_eq]
    exact hx.trans (by exact_mod_cast hb_ge)
  have hpow := (Real.rpow_le_rpow_of_exponent_le hbase (by linarith : 2.14001 - ε ≤ (2.14001 : ℝ))).trans hex
  exact ⟨_, f, by simpa [sensitivity_campaign] using hs,
    by simpa [sensitivity_campaign, blockSensitivity_campaign] using hpow⟩

end Lean214

/- Source module: TransferLossNumericDefs. -/

namespace Lean214.Numeric

/-- Translate zero-based certificate thresholds to the shifted gate ranks,
with zero the all-inactive rank. -/
def Entry.toRowSpec (e : Entry) : RowSpec :=
  ⟨e.guard+1,e.quota,(fun d => e.lo d+1),(fun d => e.hi d+1)⟩

end Lean214.Numeric

/- Source module: TransferCore. -/

/-! Local one-bit repair for a paired row. Ranks and thresholds may all be
shifted by one, so that rank zero denotes the inactive input. -/

namespace Lean214.Transfer

/-- A pair meets the two sorted cutoffs. -/
def meets (t u x y : Nat) : Prop :=
  t ≤ x ∧ t ≤ y ∧ (u ≤ x ∨ u ≤ y)

/-- A row target, including the guard quota. -/
def target (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) : Prop :=
  d ≤ q ∧ meets (lo d) (hi d) x y

theorem meets_iff_min_max (t u x y : Nat) :
    meets t u x y ↔ t ≤ min x y ∧ u ≤ max x y := by
  simp [meets, le_min_iff, le_max_iff, and_assoc]

theorem meets_comm (t u x y : Nat) : meets t u x y ↔ meets t u y x := by
  simp [meets, and_left_comm, or_comm]

theorem target_mono_count {q : Nat} {lo hi : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) {d e x y : Nat} (hde : d ≤ e)
    (h : target q lo hi e x y) : target q lo hi d x y := by
  rcases h with ⟨hq, hx, hy, hxy⟩
  exact ⟨hde.trans hq,(hlo hde).trans hx,(hlo hde).trans hy,
    hxy.imp ((hhi hde).trans ·) ((hhi hde).trans ·)⟩

/-- Required value of the changing socket when the mate is fixed, if possible. -/
def needed (t u mate : Nat) : Option Nat :=
  if u ≤ mate then some t else if t ≤ mate then some u else none

theorem meets_iff_needed {t u x y : Nat} (htu : t ≤ u) :
    meets t u x y ↔ ∃ n, needed t u y = some n ∧ n ≤ x := by
  by_cases hu : u ≤ y
  · have ht : t ≤ y := htu.trans hu
    simp [meets, needed, hu, ht]
  · by_cases ht : t ≤ y
    · simp [meets, needed, hu, ht]
      exact fun h => htu.trans h
    · simp [meets, needed, hu, ht]

/-- A repair to one target socket must cross its minimal feasible value. -/
theorem own_gain {q d x x' y : Nat} {lo hi : Nat → Nat}
    (htu : lo d ≤ hi d) (before : ¬ target q lo hi d x y)
    (after : target q lo hi d x' y) :
    d ≤ q ∧ lo d ≤ y ∧
      ∃ n, needed (lo d) (hi d) y = some n ∧ x < n ∧ n ≤ x' := by
  obtain ⟨n, hn, hn'⟩ := (meets_iff_needed htu).1 after.2
  refine ⟨after.1, after.2.2.1, n, hn, ?_, hn'⟩
  by_contra! h
  exact before ⟨after.1,(meets_iff_needed htu).2 ⟨n,hn,h⟩⟩

/-- If both sockets were already below the guard cutoff then an own-target
repair is impossible, since the unchanged mate would stay too small. -/
theorem own_gain_mate_active {q d x x' y g : Nat} {lo hi : Nat → Nat}
    (hg : g ≤ lo d) (after : target q lo hi d x' y) : g ≤ y :=
  hg.trans after.2.2.1

/-- Conversely, a one-socket loss must cross down through its minimal target. -/
theorem own_loss {q d x x' y : Nat} {lo hi : Nat → Nat}
    (htu : lo d ≤ hi d) (before : target q lo hi d x y)
    (after : ¬ target q lo hi d x' y) :
    ∃ n, needed (lo d) (hi d) y = some n ∧ x' < n ∧ n ≤ x := by
  obtain ⟨n, hn, hnx⟩ := (meets_iff_needed htu).1 before.2
  refine ⟨n,hn,?_,hnx⟩
  by_contra! h
  exact after ⟨before.1,(meets_iff_needed htu).2 ⟨n,hn,h⟩⟩

/-- Number of currently failing outgoing guards. -/
def failures {V : Type*} (neighbors : Finset V) (threshold : Nat) (read : V → Nat) : Nat :=
  (neighbors.filter (fun v => threshold ≤ read v)).card

theorem failures_congr {V : Type*} {s : Finset V} {g : Nat} {x y : V → Nat}
    (h : ∀ v ∈ s, x v = y v) : failures s g x = failures s g y := by
  unfold failures
  congr 1
  exact Finset.filter_congr (fun v hv => by rw [h v hv])

theorem failures_antitone_cutoff {V : Type*} {s : Finset V} {g h : Nat}
    {x : V → Nat} (hgh : g ≤ h) : failures s h x ≤ failures s g x := by
  apply Finset.card_le_card
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hvs, hhv⟩
  exact Finset.mem_filter.mpr ⟨hvs, hgh.trans hhv⟩

theorem failures_split {V : Type*} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∈ s) (g : Nat) (x : V → Nat) :
    failures s g x = failures (s.erase v) g x + if g ≤ x v then 1 else 0 := by
  unfold failures
  conv_lhs => rw [← Finset.insert_erase hv, Finset.filter_insert]
  by_cases h : g ≤ x v <;> simp [h]

/-- A strict decrease at a fixed row under a change localized to one head
amounts to precisely one removed failure. The changed head crosses the cutoff. -/
theorem failures_drop {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g : Nat} (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (drop : failures s g y < failures s g x) :
    z ∈ s ∧ g ≤ x z ∧ y z < g ∧ failures s g x = failures s g y + 1 := by
  have hz : z ∈ s := by
    by_contra hz
    have := failures_congr (s := s) (g := g) (x := x) (y := y)
      (fun v hv => away v hv (fun e => hz (e ▸ hv)))
    omega
  have rest : failures (s.erase z) g x = failures (s.erase z) g y := by
    apply failures_congr
    intro v hv
    exact away v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  have ex := failures_split hz g x
  have ey := failures_split hz g y
  refine ⟨hz, ?_⟩
  by_cases hx : g ≤ x z <;> by_cases hy : g ≤ y z <;>
    simp only [hx, hy, if_true, if_false] at ex ey <;> omega

/-- Winning with unchanged targets forces a guard decrease. -/
theorem guard_gain {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g q l r : Nat} {lo hi : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (before : ¬ target q lo hi (failures s g x) l r)
    (after : target q lo hi (failures s g y) l r) :
    z ∈ s ∧ g ≤ x z ∧ y z < g ∧
      failures s g x = failures s g y + 1 ∧
      1 ≤ failures s g x ∧ failures s g x ≤ q+1 := by
  have hd : failures s g y < failures s g x := by
    by_contra! h
    exact before (target_mono_count hlo hhi h after)
  obtain ⟨hz, hx, hy, eq⟩ := failures_drop away hd
  exact ⟨hz,hx,hy,eq,by omega,by have := after.1; omega⟩

/-- A guard repair that enters both the weak and strong levels must fall
from at least the weak cutoff to below the strong cutoff. -/
theorem guard_gain_two_cutoffs {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g G q Q l r : Nat} {lo hi LO HI : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) (hLO : Monotone LO) (hHI : Monotone HI)
    (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (weak0 : ¬ target Q LO HI (failures s G x) l r)
    (weak1 : target Q LO HI (failures s G y) l r)
    (strong0 : ¬ target q lo hi (failures s g x) l r)
    (strong1 : target q lo hi (failures s g y) l r) :
    z ∈ s ∧ G ≤ x z ∧ y z < g ∧
      failures s g x = failures s g y+1 ∧ target q lo hi (failures s g x-1) l r := by
  obtain ⟨_, hx, _, _, _, _⟩ := guard_gain hLO hHI away weak0 weak1
  obtain ⟨hz, _, hy, eq, _, _⟩ := guard_gain hlo hhi away strong0 strong1
  exact ⟨hz,hx,hy,eq,by simpa [eq] using strong1⟩

end Lean214.Transfer

/- Source module: Transfer. -/

namespace Lean214.Transfer

/-- Pointwise adjacency after one input-bit flip inside the socket (p,b). -/
def SingleSocket {N : Nat} (x y : Fin N → Bool → Nat) (p : Fin N) (b : Bool) : Prop :=
  ∀ w t, w ≠ p ∨ t ≠ b → x w t = y w t

/-- Static numeric monotonicity conditions for a single entry. -/
structure Regular (s : RowSpec) : Prop where
  lower_mono : Monotone s.lower
  upper_mono : Monotone s.upper
  ordered : ∀ d, d ≤ s.quota → s.lower d ≤ s.upper d
  above_guard : ∀ d, d ≤ s.quota → s.guard ≤ s.lower d

/-- Weak entry a is nested below strong entry c. -/
structure OrderedEntries (a c : RowSpec) : Prop where
  cutoff : c.guard ≤ a.guard
  quota : c.quota ≤ a.quota
  lower : ∀ d, d ≤ c.quota → a.lower d ≤ c.lower d
  upper : ∀ d, d ≤ c.quota → a.upper d ≤ c.upper d

theorem wins_iff_target {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A s x v ↔
      target s.quota s.lower s.upper (failCount A s x v) (x v false) (x v true) := by
  rw [rowWins_iff]
  unfold target
  rw [meets_iff_min_max]

theorem target_swap (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) :
    target q lo hi d x y ↔ target q lo hi d y x := by
  unfold target
  rw [meets_comm]

theorem rowWins_weaken {N : Nat} {A : Arena N} {a c : RowSpec}
    (regular : Regular a) (ord : OrderedEntries a c)
    {x : Fin N → Bool → Nat} {v : Fin N} (wins : rowWins A c x v) : rowWins A a x v := by
  rw [wins_iff_target] at wins ⊢
  let d := failCount A c x v
  have hd : failCount A a x v ≤ d := failures_antitone_cutoff ord.cutoff
  rcases wins with ⟨dq, hx, hy, hxy⟩
  exact target_mono_count regular.lower_mono regular.upper_mono hd
    ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
      hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

theorem own_failures_equal {N : Nat} {A : Arena N} {s : RowSpec}
    {x y : Fin N → Bool → Nat} {v : Fin N} {b : Bool} (one : SingleSocket x y v b) :
    failCount A s x v = failCount A s y v := by
  apply failures_congr
  intro w hw
  have h : w ≠ v := by rintro rfl; exact A.loopless _ hw
  have eq : x w = y w := funext fun t => one w t (Or.inl h)
  rw [eq]

/-- A repaired guard reading a maximum also certifies the crossing of
the actual changed socket. All unchanged sockets below the final cutoff
were below that cutoff initially. -/
theorem readGuard_drop {sel : Option Bool} {x y : Bool → Nat} {b : Bool}
    {g G : Nat} (cut : g ≤ G) (h : ∀ t, t ≠ b → x t = y t)
    (old : G ≤ readGuard sel x) (new : readGuard sel y < g) :
    G ≤ x b ∧ y b < g := by
  cases sel with
  | some s =>
    by_cases hs : s = b
    · subst s; exact ⟨old,new⟩
    · change G ≤ x s at old
      change y s < g at new
      have := h s hs
      omega
  | none =>
    change G ≤ max (x false) (x true) at old
    change max (y false) (y true) < g at new
    rw [le_max_iff] at old
    rw [max_lt_iff] at new
    cases b
    · have := h true (by decide)
      omega
    · have := h false (by decide)
      omega

/-- The complete dichotomy for a flip that turns a losing row into a winner.
Every field is stated at the actual pre-flip input. -/
theorem row_gain_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (weak0 : ¬rowWins A a x v)
    (strong1 : rowWins A c y v) :
    let d := failCount A c x v
    (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
      ∃ k, needed (c.lower d) (c.upper d) (x v (!b)) = some k ∧
        x v b < k ∧ k ≤ y v b) ∨
    (v ≠ p ∧ p ∈ A.arrows v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
      1 ≤ d ∧ d ≤ c.quota+1 ∧
      target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  dsimp only
  have weak1 := rowWins_weaken ra ord strong1
  have strong0 : ¬rowWins A c x v := fun h => weak0 (rowWins_weaken ra ord h)
  by_cases vp : v = p
  · subst p
    have eq : failCount A c x v = failCount A c y v := own_failures_equal one
    rw [wins_iff_target] at strong0 strong1
    rw [←eq] at strong1
    have horder := rc.ordered _ strong1.1
    left
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at strong1
      rw [target_swap] at strong0 strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
  · right
    have targeteq : x v = y v := funext fun t => one v t (Or.inl vp)
    rw [wins_iff_target] at weak0 weak1 strong0 strong1
    rw [←targeteq] at weak1 strong1
    let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
    let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
    have away : ∀ w ∈ A.arrows v, w ≠ p → X w = Y w := by
      intro w _ h
      have eq : x w = y w := funext fun t => one w t (Or.inl h)
      simp [X,Y,eq]
    obtain ⟨mem,old,newR,eq,post⟩ := guard_gain_two_cutoffs
      rc.lower_mono rc.upper_mono ra.lower_mono ra.upper_mono away weak0 weak1 strong0 strong1
    obtain ⟨cross0,cross1⟩ := readGuard_drop ord.cutoff (fun t ht => one p t (Or.inr ht)) old newR
    have hz : 1 ≤ failCount A c x v := by change 1 ≤ failures _ _ X; omega
    have hb := post.1
    exact ⟨vp,mem,cross0,cross1,hz,by change failures _ _ X ≤ _; omega,post⟩

/-- Pass from a crossing of the parent rank to the same row dichotomy. -/
theorem parent_gain_classification {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    ∃ v, let a := recipe i; let c := recipe j; let d := failCount A c x v
      (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
        ∃ n, needed (c.lower d) (c.upper d) (x v (!b)) = some n ∧
          x v b < n ∧ n ≤ y v b) ∨
      (v ≠ p ∧ p ∈ A.arrows v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
        1 ≤ d ∧ d ≤ c.quota+1 ∧
        target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have wo : ¬rowWins A (recipe i) x v := fun h => before.not_ge
    (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  exact ⟨v,row_gain_classification ra rc ord one wo hv⟩

end Lean214.Transfer

/- Source module: Recipe. -/

/-! The finite recipe checks use the physical rank convention of Gates and the
zero-based indices of NumericData. Each of the 88 entries has at most eight
grades. The out-of-bounds array value is 22, above all attainable indices. -/
namespace Lean214

open Numeric
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private abbrev ent (t : Fin 4) (i : Fin 22) := entry t.val i.val

/-- The four phases are used cyclically, starting at phase zero. -/
def recipes214 (d : Nat) (i : Fin 22) : RowSpec :=
  (entry (d % 4) i.val).toRowSpec

private theorem sizes : ∀ (t : Fin 4) (i : Fin 22),
    (ent t i).lower.size ≤ 8 ∧ (ent t i).upper.size ≤ 8 ∧
    (ent t i).lo 0 < 22 ∧ (ent t i).hi 0 < 22 := by decide +kernel

private theorem rowFacts : ∀ (t : Fin 4) (i : Fin 22) (d : Fin 8),
    let e := ent t i
    e.lo d ≤ e.lo (d.val+1) ∧ e.hi d ≤ e.hi (d.val+1) ∧
      e.guard ≤ e.lo d ∧ e.lo d ≤ e.hi d := by decide +kernel

private theorem stepFacts : ∀ (t : Fin 4) (i : Fin 21),
    let a := ent t i.castSucc
    let c := ent t i.succ
    c.guard ≤ a.guard ∧ c.quota ≤ a.quota ∧
    ∀ d : Fin 8, a.lo d ≤ c.lo d ∧ a.hi d ≤ c.hi d := by decide +kernel

private theorem lo_after (e : Entry) {d : Nat} (h : e.lower.size ≤ d) :
    e.lo d = 22 := dif_neg (Nat.not_lt.mpr h)

private theorem hi_after (e : Entry) {d : Nat} (h : e.upper.size ≤ d) :
    e.hi d = 22 := dif_neg (Nat.not_lt.mpr h)

private theorem quota_lt (t : Fin 4) (i : Fin 22) : (ent t i).quota < 8 := by
  have hh := (sizes t i).1
  change (ent t i).lower.size - 1 < 8
  omega

private theorem grade_mono (t : Fin 4) (i : Fin 22) :
    Monotone (ent t i).lo ∧ Monotone (ent t i).hi := by
  have along (d : Nat) : (ent t i).lo d ≤ (ent t i).lo (d+1) ∧
      (ent t i).hi d ≤ (ent t i).hi (d+1) := by
    by_cases h : d < 8
    · exact ⟨(rowFacts t i ⟨d,h⟩).1,(rowFacts t i ⟨d,h⟩).2.1⟩
    · have h1 : (ent t i).lower.size ≤ d := (sizes t i).1.trans (by omega)
      have h2 : (ent t i).upper.size ≤ d := (sizes t i).2.1.trans (by omega)
      rw [lo_after _ h1, lo_after _ (h1.trans (Nat.le_succ _)),
        hi_after _ h2, hi_after _ (h2.trans (Nat.le_succ _))]
      exact ⟨le_rfl,le_rfl⟩
  exact ⟨monotone_nat_of_le_succ fun d => (along d).1,
         monotone_nat_of_le_succ fun d => (along d).2⟩

theorem recipes214_valid (d : Nat) (i : Fin 22) : BlockValid (k := 22) (recipes214 d i) := by
  let t : Fin 4 := ⟨d%4,Nat.mod_lt _ (by decide)⟩
  exact ⟨Nat.zero_lt_succ _,fun _ _ => Nat.zero_lt_succ _,
    (sizes t i).2.2.1,(sizes t i).2.2.2⟩

theorem recipes214_regular (d : Nat) (i : Fin 22) : Transfer.Regular (recipes214 d i) := by
  let t : Fin 4 := ⟨d%4,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun x y h => Nat.succ_le_succ ((grade_mono t i).1 h),
    fun x y h => Nat.succ_le_succ ((grade_mono t i).2 h),?_,?_⟩
  · intro e he
    exact Nat.succ_le_succ (rowFacts t i ⟨e,he.trans_lt (quota_lt t i)⟩).2.2.2
  · intro e he
    exact Nat.succ_le_succ (rowFacts t i ⟨e,he.trans_lt (quota_lt t i)⟩).2.2.1

theorem recipes214_ordered (d : Nat) : RecipeOrdered (recipes214 d) := by
  let t : Fin 4 := ⟨d%4,Nat.mod_lt _ (by decide)⟩
  have mg : Antitone (fun i => (ent t i).guard) :=
    Fin.antitone_iff_succ_le.mpr fun i => (stepFacts t i).1
  have mq : Antitone (fun i => (ent t i).quota) :=
    Fin.antitone_iff_succ_le.mpr fun i => (stepFacts t i).2.1
  have ml (e : Fin 8) : Monotone (fun i => (ent t i).lo e) :=
    Fin.monotone_iff_le_succ.mpr fun i => ((stepFacts t i).2.2 e).1
  have mu (e : Fin 8) : Monotone (fun i => (ent t i).hi e) :=
    Fin.monotone_iff_le_succ.mpr fun i => ((stepFacts t i).2.2 e).2
  refine ⟨fun i j h => Nat.succ_le_succ (mg h), fun i j h => mq h, ?_, ?_⟩
  · intro i j hij x y hxy hy
    exact Nat.succ_le_succ (((grade_mono t i).1 hxy).trans
      (ml ⟨y,hy.trans_lt (quota_lt t j)⟩ hij))
  · intro i j hij x y hxy hy
    exact Nat.succ_le_succ (((grade_mono t i).2 hxy).trans
      (mu ⟨y,hy.trans_lt (quota_lt t j)⟩ hij))

theorem recipes214_nested {N : Nat} (a : Arena N) (d : Nat) :
    LevelsNested a (recipes214 d) := levelsNested_of_ordered a _ (recipes214_ordered d)

theorem recipes214_entries (d : Nat) (i j : Fin 22) (hij : i ≤ j) :
    Transfer.OrderedEntries (recipes214 d i) (recipes214 d j) := by
  let h := recipes214_ordered d
  exact ⟨h.guard_anti _ _ hij,h.quota_anti _ _ hij,
    fun e he => h.lower_mono _ _ hij e e le_rfl he,
    fun e he => h.upper_mono _ _ hij e e le_rfl he⟩

end Lean214

/- Source module: NumericEnvelope. -/

namespace Lean214.Numeric

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem resetStage214 : resetOK = true := by decide +kernel

private theorem envelope0 : witnessesOK 0 = true := by decide +kernel
private theorem envelope1 : witnessesOK 1 = true := by decide +kernel
private theorem envelope2 : witnessesOK 2 = true := by decide +kernel
private theorem envelope3 : witnessesOK 3 = true := by decide +kernel

theorem witnessesStage214 (t : Nat) (ht : t < 4) : witnessesOK t = true := by
  rcases t with _ | t
  · exact envelope0
  rcases t with _ | t
  · exact envelope1
  rcases t with _ | t
  · exact envelope2
  rcases t with _ | t
  · exact envelope3
  omega
end Lean214.Numeric

/- Source module: Certify. -/

namespace Lean214

open Numeric

/-- Decode the seed and reset inequalities certified on each triangle entry. -/
theorem reset_entries (check : resetOK = true) {i j : Nat} (hij : i ≤ j) (hj : j < 22) :
    1 ≤ (pAt 0).up i j ∧ (if j = 21 then 1 else 0) ≤ (pAt 0).down i j ∧
    (pAt 4).up i j ≤ 11582027 * (pAt 0).up i j ∧
    (pAt 4).down i j ≤ 11582027 * (pAt 0).down i j := by
  unfold resetOK at check
  have h := of_allN (of_allN check (show i < 22 by omega)) (show j-i < 22-i by omega)
  dsimp only at h
  rw [show i+(j-i) = j by omega] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

/-- Once the two local counting bounds hold for the chosen arena, the exact
tables determine the four-stage certificate for the recursive Boolean family. -/
def certifiedFourStages {a : Arena 6015} (raw : RawStageBounds a recipes214)
    (selected : ∀ t < 4, witnessesOK t = true) (reset : resetOK = true) :
    FourStageCertificate a recipes214 where
  up t := (pAt t).up
  down t := (pAt t).down
  valid := recipes214_valid
  seedUp _ _ hij hj := (reset_entries reset hij hj).1
  seedDown i hi := by
    have h := (reset_entries reset (i := i) (j := 21) (by omega) (by decide)).2.1
    simpa using h
  step := raw.step selected
  resetUp _ _ hij hj := (reset_entries reset hij hj).2.2.1
  resetDown _ _ hij hj := (reset_entries reset hij hj).2.2.2

theorem achieve_of_rawStageBounds {a : Arena 6015} (raw : RawStageBounds a recipes214) :
    SensitivityCampaign.AchievesExponent (2.14001 : ℝ) :=
  achieve_of_certificate (certifiedFourStages raw witnessesStage214 resetStage214)

end Lean214

/- Source module: NumericFinite0. -/

namespace Lean214.Numeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def gainBlock0_0 : List (Nat × GainCert) := ((gainCerts 0).drop 0).take 2
private theorem gainGood0_0 : gainBlock0_0.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_2 : List (Nat × GainCert) := ((gainCerts 0).drop 2).take 2
private theorem gainGood0_2 : gainBlock0_2.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_4 : List (Nat × GainCert) := ((gainCerts 0).drop 4).take 2
private theorem gainGood0_4 : gainBlock0_4.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_6 : List (Nat × GainCert) := ((gainCerts 0).drop 6).take 2
private theorem gainGood0_6 : gainBlock0_6.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_8 : List (Nat × GainCert) := ((gainCerts 0).drop 8).take 2
private theorem gainGood0_8 : gainBlock0_8.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_10 : List (Nat × GainCert) := ((gainCerts 0).drop 10).take 2
private theorem gainGood0_10 : gainBlock0_10.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_12 : List (Nat × GainCert) := ((gainCerts 0).drop 12).take 2
private theorem gainGood0_12 : gainBlock0_12.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_14 : List (Nat × GainCert) := ((gainCerts 0).drop 14).take 2
private theorem gainGood0_14 : gainBlock0_14.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_16 : List (Nat × GainCert) := ((gainCerts 0).drop 16).take 2
private theorem gainGood0_16 : gainBlock0_16.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_18 : List (Nat × GainCert) := ((gainCerts 0).drop 18).take 2
private theorem gainGood0_18 : gainBlock0_18.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_20 : List (Nat × GainCert) := ((gainCerts 0).drop 20).take 2
private theorem gainGood0_20 : gainBlock0_20.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_22 : List (Nat × GainCert) := ((gainCerts 0).drop 22).take 2
private theorem gainGood0_22 : gainBlock0_22.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_24 : List (Nat × GainCert) := ((gainCerts 0).drop 24).take 2
private theorem gainGood0_24 : gainBlock0_24.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_26 : List (Nat × GainCert) := ((gainCerts 0).drop 26).take 2
private theorem gainGood0_26 : gainBlock0_26.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_28 : List (Nat × GainCert) := ((gainCerts 0).drop 28).take 2
private theorem gainGood0_28 : gainBlock0_28.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_30 : List (Nat × GainCert) := ((gainCerts 0).drop 30).take 2
private theorem gainGood0_30 : gainBlock0_30.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_32 : List (Nat × GainCert) := ((gainCerts 0).drop 32).take 2
private theorem gainGood0_32 : gainBlock0_32.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_34 : List (Nat × GainCert) := ((gainCerts 0).drop 34).take 2
private theorem gainGood0_34 : gainBlock0_34.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

private def gainBlock0_36 : List (Nat × GainCert) := ((gainCerts 0).drop 36).take 2
private theorem gainGood0_36 : gainBlock0_36.all (fun c => gainOK 0 c.1 c.2) = true := by decide +kernel

theorem gainStage0 : (gainCerts 0).all (fun c => gainOK 0 c.1 c.2) = true := by
  rw [show gainCerts 0 = (gainBlock0_0 ++ gainBlock0_2 ++ gainBlock0_4 ++ gainBlock0_6 ++ gainBlock0_8 ++ gainBlock0_10 ++ gainBlock0_12 ++ gainBlock0_14 ++ gainBlock0_16 ++ gainBlock0_18 ++ gainBlock0_20 ++ gainBlock0_22 ++ gainBlock0_24 ++ gainBlock0_26 ++ gainBlock0_28 ++ gainBlock0_30 ++ gainBlock0_32 ++ gainBlock0_34 ++ gainBlock0_36) from rfl]
  simp only [List.all_append, gainGood0_0, gainGood0_2, gainGood0_4, gainGood0_6, gainGood0_8, gainGood0_10, gainGood0_12, gainGood0_14, gainGood0_16, gainGood0_18, gainGood0_20, gainGood0_22, gainGood0_24, gainGood0_26, gainGood0_28, gainGood0_30, gainGood0_32, gainGood0_34, gainGood0_36, Bool.and_self]

private def lossBlock0_0 : List (Nat × Nat) := ((lossCerts 0).drop 0).take 4
private theorem lossGood0_0 : lossBlock0_0.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_4 : List (Nat × Nat) := ((lossCerts 0).drop 4).take 4
private theorem lossGood0_4 : lossBlock0_4.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_8 : List (Nat × Nat) := ((lossCerts 0).drop 8).take 4
private theorem lossGood0_8 : lossBlock0_8.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_12 : List (Nat × Nat) := ((lossCerts 0).drop 12).take 4
private theorem lossGood0_12 : lossBlock0_12.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_16 : List (Nat × Nat) := ((lossCerts 0).drop 16).take 4
private theorem lossGood0_16 : lossBlock0_16.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_20 : List (Nat × Nat) := ((lossCerts 0).drop 20).take 4
private theorem lossGood0_20 : lossBlock0_20.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_24 : List (Nat × Nat) := ((lossCerts 0).drop 24).take 4
private theorem lossGood0_24 : lossBlock0_24.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_28 : List (Nat × Nat) := ((lossCerts 0).drop 28).take 4
private theorem lossGood0_28 : lossBlock0_28.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_32 : List (Nat × Nat) := ((lossCerts 0).drop 32).take 4
private theorem lossGood0_32 : lossBlock0_32.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_36 : List (Nat × Nat) := ((lossCerts 0).drop 36).take 4
private theorem lossGood0_36 : lossBlock0_36.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_40 : List (Nat × Nat) := ((lossCerts 0).drop 40).take 4
private theorem lossGood0_40 : lossBlock0_40.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_44 : List (Nat × Nat) := ((lossCerts 0).drop 44).take 4
private theorem lossGood0_44 : lossBlock0_44.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

private def lossBlock0_48 : List (Nat × Nat) := ((lossCerts 0).drop 48).take 4
private theorem lossGood0_48 : lossBlock0_48.all (fun c => lossOK 0 c.1 c.2) = true := by decide +kernel

theorem lossStage0 : (lossCerts 0).all (fun c => lossOK 0 c.1 c.2) = true := by
  rw [show lossCerts 0 = (lossBlock0_0 ++ lossBlock0_4 ++ lossBlock0_8 ++ lossBlock0_12 ++ lossBlock0_16 ++ lossBlock0_20 ++ lossBlock0_24 ++ lossBlock0_28 ++ lossBlock0_32 ++ lossBlock0_36 ++ lossBlock0_40 ++ lossBlock0_44 ++ lossBlock0_48) from rfl]
  simp only [List.all_append, lossGood0_0, lossGood0_4, lossGood0_8, lossGood0_12, lossGood0_16, lossGood0_20, lossGood0_24, lossGood0_28, lossGood0_32, lossGood0_36, lossGood0_40, lossGood0_44, lossGood0_48, Bool.and_self]

end Lean214.Numeric

/- Source module: NumericFinite1. -/

namespace Lean214.Numeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def gainBlock1_0 : List (Nat × GainCert) := ((gainCerts 1).drop 0).take 2
private theorem gainGood1_0 : gainBlock1_0.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_2 : List (Nat × GainCert) := ((gainCerts 1).drop 2).take 2
private theorem gainGood1_2 : gainBlock1_2.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_4 : List (Nat × GainCert) := ((gainCerts 1).drop 4).take 2
private theorem gainGood1_4 : gainBlock1_4.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_6 : List (Nat × GainCert) := ((gainCerts 1).drop 6).take 2
private theorem gainGood1_6 : gainBlock1_6.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_8 : List (Nat × GainCert) := ((gainCerts 1).drop 8).take 2
private theorem gainGood1_8 : gainBlock1_8.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_10 : List (Nat × GainCert) := ((gainCerts 1).drop 10).take 2
private theorem gainGood1_10 : gainBlock1_10.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_12 : List (Nat × GainCert) := ((gainCerts 1).drop 12).take 2
private theorem gainGood1_12 : gainBlock1_12.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_14 : List (Nat × GainCert) := ((gainCerts 1).drop 14).take 2
private theorem gainGood1_14 : gainBlock1_14.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_16 : List (Nat × GainCert) := ((gainCerts 1).drop 16).take 2
private theorem gainGood1_16 : gainBlock1_16.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_18 : List (Nat × GainCert) := ((gainCerts 1).drop 18).take 2
private theorem gainGood1_18 : gainBlock1_18.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_20 : List (Nat × GainCert) := ((gainCerts 1).drop 20).take 2
private theorem gainGood1_20 : gainBlock1_20.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_22 : List (Nat × GainCert) := ((gainCerts 1).drop 22).take 2
private theorem gainGood1_22 : gainBlock1_22.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_24 : List (Nat × GainCert) := ((gainCerts 1).drop 24).take 2
private theorem gainGood1_24 : gainBlock1_24.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_26 : List (Nat × GainCert) := ((gainCerts 1).drop 26).take 2
private theorem gainGood1_26 : gainBlock1_26.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_28 : List (Nat × GainCert) := ((gainCerts 1).drop 28).take 2
private theorem gainGood1_28 : gainBlock1_28.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_30 : List (Nat × GainCert) := ((gainCerts 1).drop 30).take 2
private theorem gainGood1_30 : gainBlock1_30.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_32 : List (Nat × GainCert) := ((gainCerts 1).drop 32).take 2
private theorem gainGood1_32 : gainBlock1_32.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_34 : List (Nat × GainCert) := ((gainCerts 1).drop 34).take 2
private theorem gainGood1_34 : gainBlock1_34.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_36 : List (Nat × GainCert) := ((gainCerts 1).drop 36).take 2
private theorem gainGood1_36 : gainBlock1_36.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

private def gainBlock1_38 : List (Nat × GainCert) := ((gainCerts 1).drop 38).take 2
private theorem gainGood1_38 : gainBlock1_38.all (fun c => gainOK 1 c.1 c.2) = true := by decide +kernel

theorem gainStage1 : (gainCerts 1).all (fun c => gainOK 1 c.1 c.2) = true := by
  rw [show gainCerts 1 = (gainBlock1_0 ++ gainBlock1_2 ++ gainBlock1_4 ++ gainBlock1_6 ++ gainBlock1_8 ++ gainBlock1_10 ++ gainBlock1_12 ++ gainBlock1_14 ++ gainBlock1_16 ++ gainBlock1_18 ++ gainBlock1_20 ++ gainBlock1_22 ++ gainBlock1_24 ++ gainBlock1_26 ++ gainBlock1_28 ++ gainBlock1_30 ++ gainBlock1_32 ++ gainBlock1_34 ++ gainBlock1_36 ++ gainBlock1_38) from rfl]
  simp only [List.all_append, gainGood1_0, gainGood1_2, gainGood1_4, gainGood1_6, gainGood1_8, gainGood1_10, gainGood1_12, gainGood1_14, gainGood1_16, gainGood1_18, gainGood1_20, gainGood1_22, gainGood1_24, gainGood1_26, gainGood1_28, gainGood1_30, gainGood1_32, gainGood1_34, gainGood1_36, gainGood1_38, Bool.and_self]

private def lossBlock1_0 : List (Nat × Nat) := ((lossCerts 1).drop 0).take 4
private theorem lossGood1_0 : lossBlock1_0.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_4 : List (Nat × Nat) := ((lossCerts 1).drop 4).take 4
private theorem lossGood1_4 : lossBlock1_4.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_8 : List (Nat × Nat) := ((lossCerts 1).drop 8).take 4
private theorem lossGood1_8 : lossBlock1_8.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_12 : List (Nat × Nat) := ((lossCerts 1).drop 12).take 4
private theorem lossGood1_12 : lossBlock1_12.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_16 : List (Nat × Nat) := ((lossCerts 1).drop 16).take 4
private theorem lossGood1_16 : lossBlock1_16.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_20 : List (Nat × Nat) := ((lossCerts 1).drop 20).take 4
private theorem lossGood1_20 : lossBlock1_20.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_24 : List (Nat × Nat) := ((lossCerts 1).drop 24).take 4
private theorem lossGood1_24 : lossBlock1_24.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_28 : List (Nat × Nat) := ((lossCerts 1).drop 28).take 4
private theorem lossGood1_28 : lossBlock1_28.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_32 : List (Nat × Nat) := ((lossCerts 1).drop 32).take 4
private theorem lossGood1_32 : lossBlock1_32.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_36 : List (Nat × Nat) := ((lossCerts 1).drop 36).take 4
private theorem lossGood1_36 : lossBlock1_36.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_40 : List (Nat × Nat) := ((lossCerts 1).drop 40).take 4
private theorem lossGood1_40 : lossBlock1_40.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_44 : List (Nat × Nat) := ((lossCerts 1).drop 44).take 4
private theorem lossGood1_44 : lossBlock1_44.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

private def lossBlock1_48 : List (Nat × Nat) := ((lossCerts 1).drop 48).take 4
private theorem lossGood1_48 : lossBlock1_48.all (fun c => lossOK 1 c.1 c.2) = true := by decide +kernel

theorem lossStage1 : (lossCerts 1).all (fun c => lossOK 1 c.1 c.2) = true := by
  rw [show lossCerts 1 = (lossBlock1_0 ++ lossBlock1_4 ++ lossBlock1_8 ++ lossBlock1_12 ++ lossBlock1_16 ++ lossBlock1_20 ++ lossBlock1_24 ++ lossBlock1_28 ++ lossBlock1_32 ++ lossBlock1_36 ++ lossBlock1_40 ++ lossBlock1_44 ++ lossBlock1_48) from rfl]
  simp only [List.all_append, lossGood1_0, lossGood1_4, lossGood1_8, lossGood1_12, lossGood1_16, lossGood1_20, lossGood1_24, lossGood1_28, lossGood1_32, lossGood1_36, lossGood1_40, lossGood1_44, lossGood1_48, Bool.and_self]

end Lean214.Numeric

/- Source module: NumericFinite2. -/

namespace Lean214.Numeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def gainBlock2_0 : List (Nat × GainCert) := ((gainCerts 2).drop 0).take 2
private theorem gainGood2_0 : gainBlock2_0.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_2 : List (Nat × GainCert) := ((gainCerts 2).drop 2).take 2
private theorem gainGood2_2 : gainBlock2_2.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_4 : List (Nat × GainCert) := ((gainCerts 2).drop 4).take 2
private theorem gainGood2_4 : gainBlock2_4.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_6 : List (Nat × GainCert) := ((gainCerts 2).drop 6).take 2
private theorem gainGood2_6 : gainBlock2_6.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_8 : List (Nat × GainCert) := ((gainCerts 2).drop 8).take 2
private theorem gainGood2_8 : gainBlock2_8.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_10 : List (Nat × GainCert) := ((gainCerts 2).drop 10).take 2
private theorem gainGood2_10 : gainBlock2_10.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_12 : List (Nat × GainCert) := ((gainCerts 2).drop 12).take 2
private theorem gainGood2_12 : gainBlock2_12.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_14 : List (Nat × GainCert) := ((gainCerts 2).drop 14).take 2
private theorem gainGood2_14 : gainBlock2_14.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_16 : List (Nat × GainCert) := ((gainCerts 2).drop 16).take 2
private theorem gainGood2_16 : gainBlock2_16.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_18 : List (Nat × GainCert) := ((gainCerts 2).drop 18).take 2
private theorem gainGood2_18 : gainBlock2_18.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_20 : List (Nat × GainCert) := ((gainCerts 2).drop 20).take 2
private theorem gainGood2_20 : gainBlock2_20.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_22 : List (Nat × GainCert) := ((gainCerts 2).drop 22).take 2
private theorem gainGood2_22 : gainBlock2_22.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_24 : List (Nat × GainCert) := ((gainCerts 2).drop 24).take 2
private theorem gainGood2_24 : gainBlock2_24.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_26 : List (Nat × GainCert) := ((gainCerts 2).drop 26).take 2
private theorem gainGood2_26 : gainBlock2_26.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_28 : List (Nat × GainCert) := ((gainCerts 2).drop 28).take 2
private theorem gainGood2_28 : gainBlock2_28.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_30 : List (Nat × GainCert) := ((gainCerts 2).drop 30).take 2
private theorem gainGood2_30 : gainBlock2_30.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_32 : List (Nat × GainCert) := ((gainCerts 2).drop 32).take 2
private theorem gainGood2_32 : gainBlock2_32.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_34 : List (Nat × GainCert) := ((gainCerts 2).drop 34).take 2
private theorem gainGood2_34 : gainBlock2_34.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_36 : List (Nat × GainCert) := ((gainCerts 2).drop 36).take 2
private theorem gainGood2_36 : gainBlock2_36.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

private def gainBlock2_38 : List (Nat × GainCert) := ((gainCerts 2).drop 38).take 2
private theorem gainGood2_38 : gainBlock2_38.all (fun c => gainOK 2 c.1 c.2) = true := by decide +kernel

theorem gainStage2 : (gainCerts 2).all (fun c => gainOK 2 c.1 c.2) = true := by
  rw [show gainCerts 2 = (gainBlock2_0 ++ gainBlock2_2 ++ gainBlock2_4 ++ gainBlock2_6 ++ gainBlock2_8 ++ gainBlock2_10 ++ gainBlock2_12 ++ gainBlock2_14 ++ gainBlock2_16 ++ gainBlock2_18 ++ gainBlock2_20 ++ gainBlock2_22 ++ gainBlock2_24 ++ gainBlock2_26 ++ gainBlock2_28 ++ gainBlock2_30 ++ gainBlock2_32 ++ gainBlock2_34 ++ gainBlock2_36 ++ gainBlock2_38) from rfl]
  simp only [List.all_append, gainGood2_0, gainGood2_2, gainGood2_4, gainGood2_6, gainGood2_8, gainGood2_10, gainGood2_12, gainGood2_14, gainGood2_16, gainGood2_18, gainGood2_20, gainGood2_22, gainGood2_24, gainGood2_26, gainGood2_28, gainGood2_30, gainGood2_32, gainGood2_34, gainGood2_36, gainGood2_38, Bool.and_self]

private def lossBlock2_0 : List (Nat × Nat) := ((lossCerts 2).drop 0).take 4
private theorem lossGood2_0 : lossBlock2_0.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_4 : List (Nat × Nat) := ((lossCerts 2).drop 4).take 4
private theorem lossGood2_4 : lossBlock2_4.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_8 : List (Nat × Nat) := ((lossCerts 2).drop 8).take 4
private theorem lossGood2_8 : lossBlock2_8.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_12 : List (Nat × Nat) := ((lossCerts 2).drop 12).take 4
private theorem lossGood2_12 : lossBlock2_12.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_16 : List (Nat × Nat) := ((lossCerts 2).drop 16).take 4
private theorem lossGood2_16 : lossBlock2_16.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_20 : List (Nat × Nat) := ((lossCerts 2).drop 20).take 4
private theorem lossGood2_20 : lossBlock2_20.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_24 : List (Nat × Nat) := ((lossCerts 2).drop 24).take 4
private theorem lossGood2_24 : lossBlock2_24.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_28 : List (Nat × Nat) := ((lossCerts 2).drop 28).take 4
private theorem lossGood2_28 : lossBlock2_28.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_32 : List (Nat × Nat) := ((lossCerts 2).drop 32).take 4
private theorem lossGood2_32 : lossBlock2_32.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_36 : List (Nat × Nat) := ((lossCerts 2).drop 36).take 4
private theorem lossGood2_36 : lossBlock2_36.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_40 : List (Nat × Nat) := ((lossCerts 2).drop 40).take 4
private theorem lossGood2_40 : lossBlock2_40.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_44 : List (Nat × Nat) := ((lossCerts 2).drop 44).take 4
private theorem lossGood2_44 : lossBlock2_44.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_48 : List (Nat × Nat) := ((lossCerts 2).drop 48).take 4
private theorem lossGood2_48 : lossBlock2_48.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_52 : List (Nat × Nat) := ((lossCerts 2).drop 52).take 4
private theorem lossGood2_52 : lossBlock2_52.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

private def lossBlock2_56 : List (Nat × Nat) := ((lossCerts 2).drop 56).take 4
private theorem lossGood2_56 : lossBlock2_56.all (fun c => lossOK 2 c.1 c.2) = true := by decide +kernel

theorem lossStage2 : (lossCerts 2).all (fun c => lossOK 2 c.1 c.2) = true := by
  rw [show lossCerts 2 = (lossBlock2_0 ++ lossBlock2_4 ++ lossBlock2_8 ++ lossBlock2_12 ++ lossBlock2_16 ++ lossBlock2_20 ++ lossBlock2_24 ++ lossBlock2_28 ++ lossBlock2_32 ++ lossBlock2_36 ++ lossBlock2_40 ++ lossBlock2_44 ++ lossBlock2_48 ++ lossBlock2_52 ++ lossBlock2_56) from rfl]
  simp only [List.all_append, lossGood2_0, lossGood2_4, lossGood2_8, lossGood2_12, lossGood2_16, lossGood2_20, lossGood2_24, lossGood2_28, lossGood2_32, lossGood2_36, lossGood2_40, lossGood2_44, lossGood2_48, lossGood2_52, lossGood2_56, Bool.and_self]

end Lean214.Numeric

/- Source module: NumericFinite3. -/

namespace Lean214.Numeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def gainBlock3_0 : List (Nat × GainCert) := ((gainCerts 3).drop 0).take 2
private theorem gainGood3_0 : gainBlock3_0.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_2 : List (Nat × GainCert) := ((gainCerts 3).drop 2).take 2
private theorem gainGood3_2 : gainBlock3_2.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_4 : List (Nat × GainCert) := ((gainCerts 3).drop 4).take 2
private theorem gainGood3_4 : gainBlock3_4.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_6 : List (Nat × GainCert) := ((gainCerts 3).drop 6).take 2
private theorem gainGood3_6 : gainBlock3_6.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_8 : List (Nat × GainCert) := ((gainCerts 3).drop 8).take 2
private theorem gainGood3_8 : gainBlock3_8.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_10 : List (Nat × GainCert) := ((gainCerts 3).drop 10).take 2
private theorem gainGood3_10 : gainBlock3_10.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_12 : List (Nat × GainCert) := ((gainCerts 3).drop 12).take 2
private theorem gainGood3_12 : gainBlock3_12.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_14 : List (Nat × GainCert) := ((gainCerts 3).drop 14).take 2
private theorem gainGood3_14 : gainBlock3_14.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_16 : List (Nat × GainCert) := ((gainCerts 3).drop 16).take 2
private theorem gainGood3_16 : gainBlock3_16.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_18 : List (Nat × GainCert) := ((gainCerts 3).drop 18).take 2
private theorem gainGood3_18 : gainBlock3_18.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_20 : List (Nat × GainCert) := ((gainCerts 3).drop 20).take 2
private theorem gainGood3_20 : gainBlock3_20.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_22 : List (Nat × GainCert) := ((gainCerts 3).drop 22).take 2
private theorem gainGood3_22 : gainBlock3_22.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_24 : List (Nat × GainCert) := ((gainCerts 3).drop 24).take 2
private theorem gainGood3_24 : gainBlock3_24.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_26 : List (Nat × GainCert) := ((gainCerts 3).drop 26).take 2
private theorem gainGood3_26 : gainBlock3_26.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_28 : List (Nat × GainCert) := ((gainCerts 3).drop 28).take 2
private theorem gainGood3_28 : gainBlock3_28.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_30 : List (Nat × GainCert) := ((gainCerts 3).drop 30).take 2
private theorem gainGood3_30 : gainBlock3_30.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_32 : List (Nat × GainCert) := ((gainCerts 3).drop 32).take 2
private theorem gainGood3_32 : gainBlock3_32.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_34 : List (Nat × GainCert) := ((gainCerts 3).drop 34).take 2
private theorem gainGood3_34 : gainBlock3_34.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_36 : List (Nat × GainCert) := ((gainCerts 3).drop 36).take 2
private theorem gainGood3_36 : gainBlock3_36.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

private def gainBlock3_38 : List (Nat × GainCert) := ((gainCerts 3).drop 38).take 2
private theorem gainGood3_38 : gainBlock3_38.all (fun c => gainOK 3 c.1 c.2) = true := by decide +kernel

theorem gainStage3 : (gainCerts 3).all (fun c => gainOK 3 c.1 c.2) = true := by
  rw [show gainCerts 3 = (gainBlock3_0 ++ gainBlock3_2 ++ gainBlock3_4 ++ gainBlock3_6 ++ gainBlock3_8 ++ gainBlock3_10 ++ gainBlock3_12 ++ gainBlock3_14 ++ gainBlock3_16 ++ gainBlock3_18 ++ gainBlock3_20 ++ gainBlock3_22 ++ gainBlock3_24 ++ gainBlock3_26 ++ gainBlock3_28 ++ gainBlock3_30 ++ gainBlock3_32 ++ gainBlock3_34 ++ gainBlock3_36 ++ gainBlock3_38) from rfl]
  simp only [List.all_append, gainGood3_0, gainGood3_2, gainGood3_4, gainGood3_6, gainGood3_8, gainGood3_10, gainGood3_12, gainGood3_14, gainGood3_16, gainGood3_18, gainGood3_20, gainGood3_22, gainGood3_24, gainGood3_26, gainGood3_28, gainGood3_30, gainGood3_32, gainGood3_34, gainGood3_36, gainGood3_38, Bool.and_self]

private def lossBlock3_0 : List (Nat × Nat) := ((lossCerts 3).drop 0).take 4
private theorem lossGood3_0 : lossBlock3_0.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_4 : List (Nat × Nat) := ((lossCerts 3).drop 4).take 4
private theorem lossGood3_4 : lossBlock3_4.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_8 : List (Nat × Nat) := ((lossCerts 3).drop 8).take 4
private theorem lossGood3_8 : lossBlock3_8.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_12 : List (Nat × Nat) := ((lossCerts 3).drop 12).take 4
private theorem lossGood3_12 : lossBlock3_12.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_16 : List (Nat × Nat) := ((lossCerts 3).drop 16).take 4
private theorem lossGood3_16 : lossBlock3_16.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_20 : List (Nat × Nat) := ((lossCerts 3).drop 20).take 4
private theorem lossGood3_20 : lossBlock3_20.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_24 : List (Nat × Nat) := ((lossCerts 3).drop 24).take 4
private theorem lossGood3_24 : lossBlock3_24.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_28 : List (Nat × Nat) := ((lossCerts 3).drop 28).take 4
private theorem lossGood3_28 : lossBlock3_28.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_32 : List (Nat × Nat) := ((lossCerts 3).drop 32).take 4
private theorem lossGood3_32 : lossBlock3_32.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_36 : List (Nat × Nat) := ((lossCerts 3).drop 36).take 4
private theorem lossGood3_36 : lossBlock3_36.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

private def lossBlock3_40 : List (Nat × Nat) := ((lossCerts 3).drop 40).take 4
private theorem lossGood3_40 : lossBlock3_40.all (fun c => lossOK 3 c.1 c.2) = true := by decide +kernel

theorem lossStage3 : (lossCerts 3).all (fun c => lossOK 3 c.1 c.2) = true := by
  rw [show lossCerts 3 = (lossBlock3_0 ++ lossBlock3_4 ++ lossBlock3_8 ++ lossBlock3_12 ++ lossBlock3_16 ++ lossBlock3_20 ++ lossBlock3_24 ++ lossBlock3_28 ++ lossBlock3_32 ++ lossBlock3_36 ++ lossBlock3_40) from rfl]
  simp only [List.all_append, lossGood3_0, lossGood3_4, lossGood3_8, lossGood3_12, lossGood3_16, lossGood3_20, lossGood3_24, lossGood3_28, lossGood3_32, lossGood3_36, lossGood3_40, Bool.and_self]

end Lean214.Numeric

/- Source module: NumericChecked. -/

namespace Lean214.Numeric

/-- All four unscaled profile transfers, witnessed by kernel-checked natural
    and signed-integer comparisons. -/
theorem stageChecked (t : Nat) (ht : t < 4) : stageOK t = true := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · simp only [stageOK, gainStage0, lossStage0, witnessesStage214 0 (by decide), Bool.and_self]
  · simp only [stageOK, gainStage1, lossStage1, witnessesStage214 1 (by decide), Bool.and_self]
  · simp only [stageOK, gainStage2, lossStage2, witnessesStage214 2 (by decide), Bool.and_self]
  · simp only [stageOK, gainStage3, lossStage3, witnessesStage214 3 (by decide), Bool.and_self]

theorem gainChecked {t code : Nat} {z : GainCert} (ht : t < 4) (hz : (code,z) ∈ gainCerts t) :
    gainOK t code z = true := by
  have h := stageChecked t ht
  simp only [stageOK, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1 (code,z) hz

theorem lossChecked {t code bound : Nat} (ht : t < 4) (hb : (code,bound) ∈ lossCerts t) :
    lossOK t code bound = true := by
  have h := stageChecked t ht
  simp only [stageOK, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.2 (code,bound) hb

end Lean214.Numeric

/- Source module: TransferLoss. -/

namespace Lean214.Transfer

/-- A target pair has capacity d exactly when d is the largest permitted
failure count for its fixed two ranks. -/
def isCapacity (s : RowSpec) (x y d : Nat) : Prop :=
  ∀ e, target s.quota s.lower s.upper e x y ↔ e ≤ d

theorem exists_capacity {s : RowSpec} (reg : Regular s) {x y d : Nat}
    (hd : target s.quota s.lower s.upper d x y) :
    ∃ cap, isCapacity s x y cap ∧ d ≤ cap := by
  classical
  let allowed := (Finset.range (s.quota+1)).filter
    (fun e => target s.quota s.lower s.upper e x y)
  have mem : ∀ e, e ∈ allowed ↔ target s.quota s.lower s.upper e x y := by
    intro e
    simp only [allowed, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      exact ⟨by have := h.1; omega,h⟩
  have ne : allowed.Nonempty := ⟨d,(mem d).2 hd⟩
  let cap := allowed.max' ne
  have hit : target s.quota s.lower s.upper cap x y := (mem cap).1 (Finset.max'_mem _ _)
  refine ⟨cap,?_,Finset.le_max' _ _ ((mem d).2 hd)⟩
  intro e
  exact ⟨fun h => Finset.le_max' _ _ ((mem e).2 h),
    fun h => target_mono_count reg.lower_mono reg.upper_mono h hit⟩

theorem singleSocket_symm {N : Nat} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (h : SingleSocket x y p b) : SingleSocket y x p b :=
  fun v c hv => (h v c hv).symm

theorem target_weaken_same {a c : RowSpec} (ord : OrderedEntries a c) {d x y : Nat}
    (h : target c.quota c.lower c.upper d x y) : target a.quota a.lower a.upper d x y := by
  rcases h with ⟨dq,hx,hy,hxy⟩
  exact ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
    hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

/-- Actual weak/strong failure counts can only hit the strong target capacity
when a change at an external neighbor destroys the weak row. The changed
socket goes from below the strong cutoff to at least the weak cutoff. -/
theorem row_loss_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (strong0 : rowWins A c x v)
    (weak1 : ¬rowWins A a y v) {cap : Nat}
    (hcap : isCapacity c (x v false) (x v true) cap) :
    (v = p ∧ ∃ n, needed (a.lower cap) (a.upper cap) (x v (!b)) = some n ∧
        y v b < n ∧ n ≤ x v b) ∨
    (v ≠ p ∧ p ∈ A.arrows v ∧ x p b < c.guard ∧ a.guard ≤ y p b ∧
      failCount A a x v = cap ∧ failCount A c x v = cap ∧
      isCapacity a (x v false) (x v true) cap) := by
  have sole := row_gain_classification ra rc ord (singleSocket_symm one) weak1 strong0
  have target0 := (wins_iff_target _ _ _ _).1 strong0
  have dcle : failCount A c x v ≤ cap := (hcap _).1 target0
  have dac : failCount A a x v ≤ failCount A c x v := failures_antitone_cutoff ord.cutoff
  have pre := target_weaken_same ord ((hcap cap).2 (le_refl _))
  by_cases vp : v = p
  · subst p
    left
    have eq : failCount A a x v = failCount A a y v := own_failures_equal one
    have post : ¬ target a.quota a.lower a.upper cap (y v false) (y v true) := by
      intro h
      apply weak1
      apply (wins_iff_target _ _ _ _).2
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) h
    have ht := ra.ordered cap pre.1
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at post
      exact ⟨rfl,own_loss ht pre post⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at post
      rw [target_swap] at pre post
      exact ⟨rfl,own_loss ht pre post⟩
  · obtain h | ⟨_,hp,hnew,hold,_,_,_⟩ := sole
    · exact (vp h.1).elim
    right
    have xy : x v = y v := funext fun t => one v t (Or.inl vp)
    have nw := (wins_iff_target _ _ _ _).not.1 weak1
    have w0 := (wins_iff_target _ _ _ _).1 (rowWins_weaken ra ord strong0)
    rw [←xy] at nw
    let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
    let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
    have away : ∀ w ∈ A.arrows v, w ≠ p → Y w = X w := by
      intro w _ h
      have eq : x w = y w := funext fun t => one w t (Or.inl h)
      simp [X,Y,eq]
    obtain ⟨_,_,_,add,_,_⟩ := guard_gain ra.lower_mono ra.upper_mono away nw w0
    change failCount A a y v = failCount A a x v + 1 at add
    have nc : cap < failCount A a y v := by
      by_contra! h
      exact nw (target_mono_count ra.lower_mono ra.upper_mono h pre)
    have deq : failCount A a x v = cap := by omega
    refine ⟨vp,hp,hold,hnew,deq,by omega,?_⟩
    intro d
    constructor
    · intro hd
      by_contra! hc
      apply nw
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) hd
    · intro hd
      exact target_mono_count ra.lower_mono ra.upper_mono hd pre

/-- The exact-source optimization. A stronger next row with the identical
guard and sufficient capacity would already have won, contradicting exactness. -/
theorem capacity_discard {N : Nat} {A : Arena N} {c next : RowSpec}
    {x : Fin N → Bool → Nat} {v : Fin N} (same : c.guard = next.guard)
    (reg : Regular next) {d : Nat}
    (hc : failCount A c x v ≤ d) (hn : ¬ rowWins A next x v) :
    ¬ target next.quota next.lower next.upper d (x v false) (x v true) := by
  intro h
  apply hn
  apply (wins_iff_target _ _ _ _).2
  apply target_mono_count reg.lower_mono reg.upper_mono _ h
  simpa [failCount,same] using hc

end Lean214.Transfer

/- Source module: TransferLossGeometry. -/

namespace Lean214.Transfer

/-- All sockets from which a particular guard can take a value. A maximum gate
reads both sockets while a one-sided gate only reads its specified socket. -/
def canRead (sel : Option Bool) (b : Bool) : Prop := sel = none ∨ sel = some b

instance (sel : Option Bool) (b : Bool) : Decidable (canRead sel b) :=
  inferInstanceAs (Decidable (sel = none ∨ sel = some b))

def guardSockets {N : Nat} (A : Arena N) (v : Fin N) : Finset (Fin N × Bool) :=
  ((A.arrows v) ×ˢ Finset.univ).filter (fun s => canRead (A.selector v s.1) s.2)

@[simp] theorem mem_guardSockets {N : Nat} {A : Arena N} {v p : Fin N} {b : Bool} :
    (p,b) ∈ guardSockets A v ↔ p ∈ A.arrows v ∧ canRead (A.selector v p) b := by
  simp [guardSockets]

/-- A socket attaining the observed guard value, also in the case of a tie. -/
def witnessSide (sel : Option Bool) (r : Bool → Nat) : Bool :=
  match sel with
  | some b => b
  | none => decide (r false ≤ r true)

theorem witnessSide_canRead (sel : Option Bool) (r : Bool → Nat) :
    canRead sel (witnessSide sel r) := by cases sel <;> simp [witnessSide,canRead]

theorem witnessSide_eq (sel : Option Bool) (r : Bool → Nat) :
    r (witnessSide sel r) = readGuard sel r := by
  cases sel with
  | some b => rfl
  | none =>
    by_cases h : r false ≤ r true
    · simp [witnessSide,readGuard,h]
    · simp [witnessSide,readGuard,h,max_eq_left (Nat.le_of_not_ge h)]

/-- Eligible external sockets are those whose original value is strictly
below the strong threshold. Every failed guard removes at least one socket. -/
def coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) : Finset (Fin N × Bool) :=
  (guardSockets A v).filter (fun p => x p.1 p.2 < s.guard)

theorem card_coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    (coldSockets A s x v).card + failCount A s x v ≤ (guardSockets A v).card := by
  classical
  let hot := (guardSockets A v).filter fun p => ¬x p.1 p.2 < s.guard
  have inj : failCount A s x v ≤ hot.card := by
    let f (w : Fin N) := (w, witnessSide (A.selector v w) (x w))
    unfold failCount
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hv,ha⟩
      refine Finset.mem_filter.mpr ⟨mem_guardSockets.mpr ⟨hv,witnessSide_canRead _ _⟩,?_⟩
      change ¬x w (witnessSide (A.selector v w) (x w)) < s.guard
      rw [witnessSide_eq (A.selector v w) (x w)]
      exact Nat.not_lt.mpr ha
    · intro p _ w _ eq
      exact congrArg Prod.fst eq
  have exactCount : (coldSockets A s x v).card + hot.card = (guardSockets A v).card :=
    Finset.card_filter_add_card_filter_not _
  omega

end Lean214.Transfer

/- Source module: TransferLossCount. -/

namespace Lean214.Transfer

open scoped BigOperators Classical

private theorem external_reads {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool} (vp : v ≠ p)
    (one : SingleSocket x y p b) (win : rowWins A c x v) (lose : ¬rowWins A a y v) :
    canRead (A.selector v p) b := by
  classical
  by_contra noc
  have pre := (wins_iff_target _ _ _ _).mp (rowWins_weaken ra ord win)
  apply lose
  apply (wins_iff_target _ _ _ _).mpr
  have hown : x v = y v := funext fun t => one v t (Or.inl vp)
  have hguards : failCount A a x v = failCount A a y v := by
    apply failures_congr
    intro w _
    by_cases hw : w = p
    · subst w
      cases hs : A.selector v p with
      | none => exact (noc (Or.inl hs)).elim
      | some bit =>
        have hbit : bit ≠ b := by rintro rfl; exact noc (Or.inr hs)
        simpa only [hs,readGuard] using one p bit (Or.inr hbit)
    · have eq : x w = y w := funext fun t => one w t (Or.inl hw)
      rw [eq]
  rw [←hguards,←hown]
  exact pre

/-- Give coordinates of a child socket a unique parent-coordinate tag. -/
private def tag {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) (t : Finset I) : Finset ((Fin N × Bool) × I) :=
  t.map ⟨Prod.mk s,fun _ _ h => congrArg Prod.snd h⟩

private theorem tag_mem {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) {t : Finset I} {i : I} (hi : i ∈ t) :
    (s,i) ∈ tag s t :=
  Finset.mem_map.mpr ⟨i,hi,rfl⟩

def postAt {N : Nat} {I : Type} (rank : (I → Bool) → Nat)
    [DecidableEq I] (input : Fin N → Bool → I → Bool)
    (atSock : Fin N × Bool) (i : I) (w : Fin N) (b : Bool) : Nat :=
  if (w,b) = atSock then rank (flip (input w b) {i}) else rank (input w b)

theorem post_one {N : Nat} {I : Type} (rank : (I → Bool) → Nat)
    [DecidableEq I] (input : Fin N → Bool → I → Bool)
    (p : Fin N) (b : Bool) (i : I) :
    SingleSocket (fun w t => rank (input w t)) (postAt rank input (p,b) i) p b := by
  intro w t other
  have hn : (w,t) ≠ (p,b) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at other
  simp [postAt,hn]

/-- A fixed initially winning row is killed by at most two child losses and
the number of available guard sockets times a single child gain.
The optional guard charge occurs only when both target capacities coincide.

The row specification and scalar child ranks are shifted by one. The tables
up and down use the zero-based convention of BoundsProfile. -/
theorem row_loss_count {N k : Nat} {I : Type} [Fintype I] [decI : DecidableEq I]
    {rank : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (H : BoundsProfile k rank up down) (height : ∀ z, rank z ≤ k)
    (input : Fin N → Bool → I → Bool) {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    (gpos : 0 < c.guard) (gbound : a.guard ≤ k)
    (v : Fin N) (D : Nat) (hD : (guardSockets A v).card ≤ D)
    (wins : rowWins A c (fun w t => rank (input w t)) v)
    (cap : Nat) (hc : isCapacity c (rank (input v false)) (rank (input v true)) cap)
    (req : Bool → Nat)
    (hreq : ∀ b, needed (a.lower cap) (a.upper cap) (rank (input v (!b))) = some (req b)) :
    let x := fun w t => rank (input w t)
    let E := fun b => down (req b-1) (x v b-1)
    let L := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
    L.card ≤ E false + E true +
      (if isCapacity a (x v false) (x v true) cap
       then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
  classical
  have eqDec : decI = Classical.decEq I := Subsingleton.elim _ _
  let x : Fin N → Bool → Nat := fun w t => rank (input w t)
  let E := fun b => down (req b-1) (x v b-1)
  let own := fun b => falling rank (input v b) (req b-1)
  let P : Prop := isCapacity a (x v false) (x v true) cap
  let live : Finset (Fin N × Bool) :=
    if P ∧ failCount A c x v = cap then coldSockets A c x v else ∅
  let ext := fun s : Fin N × Bool => rising rank (input s.1 s.2) (a.guard-1)
  let allExt := live.biUnion (fun s => tag s (ext s))
  let events := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
    (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
  change events.card ≤ E false + E true + (if P then _ else 0)
  have oldTargets := target_weaken_same ord ((hc cap).2 le_rfl)
  have ng (b : Bool) : 0 < req b ∧ req b ≤ x v b := by
    have ordt := ra.ordered cap oldTargets.1
    have liveg := ra.above_guard cap oldTargets.1
    have needlb : ∀ b, a.lower cap ≤ req b := by
      intro t
      have r := hreq t
      unfold needed at r
      split at r
      · exact le_of_eq (Option.some.inj r)
      · split at r
        · exact ordt.trans (le_of_eq (Option.some.inj r))
        · simp at r
    refine ⟨lt_of_lt_of_le gpos (ord.cutoff.trans (liveg.trans (needlb b))),?_⟩
    have targetPair : meets (a.lower cap) (a.upper cap) (x v b) (x v (!b)) := by
      cases b
      · exact oldTargets.2
      · exact (meets_comm _ _ _ _).mp oldTargets.2
    obtain ⟨n, hn, hle⟩ := (meets_iff_needed ordt).mp targetPair
    have hn' : n = req b := Option.some.inj (hn.symm.trans (hreq b))
    simpa [hn'] using hle
  have ownBound (b : Bool) : (own b).card ≤ E b := by
    have hh := height (input v b)
    have hn := ng b
    apply H.2
    · omega
    · dsimp [x] at hn ⊢; omega
    · change x v b = x v b-1+1; omega
  have cover : events ⊆ (tag (v,false) (own false) ∪ tag (v,true) (own true)) ∪ allExt := by
    rintro ⟨⟨p,b⟩,i⟩ hi
    have lost := (Finset.mem_filter.mp hi).2
    have one := post_one rank input p b i
    rcases row_loss_classification ra rc ord one wins lost hc with h | h
    · obtain ⟨rfl,n,hn,hafter,_⟩ := h
      have heq : n = req b := Option.some.inj (hn.symm.trans (hreq b))
      have hh : i ∈ own b := by
        simp only [own, falling, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp := (ng b).1
        have ee : req b - 1 + 1 = req b := by omega
        rw [ee,←heq]
        simp only [postAt, if_pos rfl, if_true] at hafter
        rw [eqDec] at hafter
        exact hafter
      apply Finset.mem_union_left
      cases b
      · exact Finset.mem_union_left _ (tag_mem _ hh)
      · exact Finset.mem_union_right _ (tag_mem _ hh)
    · obtain ⟨vp,hp,hold,hnew,_,eq,strong⟩ := h
      have can := external_reads ra ord vp one wins lost
      have mem : (p,b) ∈ live := by
        have hp' : P := strong
        simp only [live, if_pos (show P ∧ failCount A c x v = cap from ⟨hp',eq⟩)]
        exact Finset.mem_filter.mpr ⟨mem_guardSockets.mpr ⟨hp,can⟩,hold⟩
      have has : i ∈ ext (p,b) := by
        simp only [ext,rising,Finset.mem_filter,Finset.mem_univ,true_and]
        have eq : a.guard-1+1 = a.guard := by have := ord.cutoff; omega
        rw [eq]
        simp only [postAt, if_pos rfl, if_true] at hnew
        rw [eqDec] at hnew
        exact hnew
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p,b),mem,tag_mem _ has⟩)
  have boundExt : allExt.card ≤ (if P then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
    by_cases full : P ∧ failCount A c x v = cap
    · have lEq : live = coldSockets A c x v := if_pos full
      have sz := card_coldSockets A c x v
      rw [full.2] at sz
      have liveBound : live.card ≤ D-cap := by rw [lEq]; omega
      have mono (s : Fin N × Bool) (hs : s ∈ live) : (tag s (ext s)).card ≤ up (c.guard-1) (a.guard-1) := by
        have cold := (Finset.mem_filter.mp (lEq ▸ hs)).2
        simp only [tag, Finset.card_map]
        apply H.1
        · have := ord.cutoff; omega
        · have := ord.cutoff; omega
        · change rank (input s.1 s.2) < _; change rank (input s.1 s.2) < c.guard at cold; omega
      rw [if_pos full.1]
      calc
        allExt.card ≤ ∑ s ∈ live, (tag s (ext s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ live, up (c.guard-1) (a.guard-1) := Finset.sum_le_sum mono
        _ = live.card * _ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ liveBound
    · have empty : live = ∅ := if_neg full
      simp [allExt,empty]
  have c0 := Finset.card_union_le (tag (v,false) (own false)) (tag (v,true) (own true))
  have c1 := Finset.card_union_le (tag (v,false) (own false) ∪ tag (v,true) (own true)) allExt
  have t0 : (tag (v,false) (own false)).card = _ := Finset.card_map _
  have t1 : (tag (v,true) (own true)).card = _ := Finset.card_map _
  rw [t0,t1] at c0
  have raw := Finset.card_le_card cover
  have b0 := ownBound false
  have b1 := ownBound true
  omega

end Lean214.Transfer

/- Source module: TransferLossNumeric. -/

namespace Lean214.Numeric

open Transfer

theorem accepts_iff_target (e : Entry) (d x y : Nat) :
    e.accepts d x y = true ↔ target e.quota e.toRowSpec.lower e.toRowSpec.upper d (x+1) (y+1) := by
  simp [Entry.accepts, target,meets_iff_min_max,Entry.toRowSpec, and_assoc]

theorem needed_eq_need (e : Entry) (d x : Nat) (h : e.lo d ≤ x) :
    needed (e.toRowSpec.lower d) (e.toRowSpec.upper d) (x+1) = some (e.need d x+1) := by
  by_cases hhi : e.hi d ≤ x <;> simp [needed, Entry.toRowSpec, Entry.need,h,hhi]

private theorem maxN_upper {n : Nat} (f : Nat → Nat) {m : Nat} (h : ∀ i < n, f i ≤ m) :
    maxN n f ≤ m := by
  have aux (xs : List Nat) (g : ∀ i ∈ xs, f i ≤ m) (z : Nat) (hz : z ≤ m) :
      xs.foldl (fun a i => max a (f i)) z ≤ m := by
    induction xs generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      exact ih (fun i hi => g i (by simp [hi])) _ (max_le hz (g x (by simp)))
  exact aux _ (fun i hi => h i (List.mem_range.mp hi)) _ (Nat.zero_le _)

theorem capacity1_eq {e : Entry} {x y d : Nat}
    (h : isCapacity e.toRowSpec (x+1) (y+1) d) : e.capacity1 x y = d+1 := by
  have hd := (h d).2 le_rfl
  have ha := (accepts_iff_target e d x y).2 hd
  apply Nat.le_antisymm
  · apply maxN_upper
    intro i _
    by_cases hi : e.accepts i x y = true
    · simp only [hi,if_true]
      have := (h i).1 ((accepts_iff_target e i x y).1 hi)
      omega
    · simp [hi]
  · have hb := le_maxN (fun i => if e.accepts i x y then i+1 else 0) (show d < e.quota+1 by have := hd.1; exact Nat.lt_succ_of_le this)
    change d+1 ≤ maxN _ _
    simpa only [ha,if_true] using hb

theorem cap_le_next_contradiction {e : Entry} {x y d : Nat} (reg : Regular e.toRowSpec)
    (nt : ¬ target e.quota e.toRowSpec.lower e.toRowSpec.upper d (x+1) (y+1)) :
    e.capacity1 x y ≤ d := by
  apply maxN_upper
  intro i _
  by_cases hi : e.accepts i x y = true
  · simp only [hi,if_true]
    by_contra! hb
    apply nt
    exact target_mono_count reg.lower_mono reg.upper_mono (by omega) ((accepts_iff_target e i x y).1 hi)
  · simp [hi]

theorem capacity1_comm (e : Entry) (x y : Nat) : e.capacity1 x y = e.capacity1 y x := by
  unfold Entry.capacity1
  congr 1
  funext d
  have h : e.accepts d x y = e.accepts d y x := by simp only [Entry.accepts,min_comm x y,max_comm x y]
  rw [h]

theorem lossAt_comm (p : Profile) (a c : Entry) (n : Option Entry) (x y : Nat) :
    lossAt p a c n x y = lossAt p a c n y x := by
  cases n with
  | none => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,Nat.add_comm]
  | some e => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,capacity1_comm e x y,Nat.add_comm]

open scoped Classical

/-- The exact checker price covers all bit flips that kill a fixed winning row,
including the optional discard at the next level. -/
theorem row_loss_le_lossAt {N : Nat} {I : Type} [Fintype I] [DecidableEq I]
    {rank : (I → Bool) → Nat} {P : Profile} (C : Nat)
    (H : BoundsProfile 22 rank (fun i j => C*P.up i j) (fun i j => C*P.down i j))
    (height : ∀ z, rank z ≤ 22) (input : Fin N → Bool → I → Bool)
    {A : Arena N} {a c : Entry} (ra : Regular a.toRowSpec) (rc : Regular c.toRowSpec)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (gb : a.guard < 22)
    (v : Fin N) (hD : (guardSockets A v).card ≤ 3014)
    (wins : rowWins A c.toRowSpec (fun w b => rank (input w b)) v)
    (next : Option Entry) (rn : ∀ e ∈ next, Regular e.toRowSpec)
    (excluded : ∀ e ∈ next, e.guard = c.guard →
      ¬ rowWins A e.toRowSpec (fun w b => rank (input w b)) v) :
    ((Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z : (Fin N × Bool) × I =>
        ¬rowWins A a.toRowSpec (postAt rank input z.1 z.2) v)).card ≤
      C * lossAt P a c next (rank (input v false)-1) (rank (input v true)-1) := by
  classical
  let r := fun w b => rank (input w b)
  let X := r v false-1
  let Y := r v true-1
  have hw := (wins_iff_target _ _ _ _).mp wins
  have positive (b : Bool) : 0 < r v b := by
    have hgl := rc.above_guard _ hw.1
    have hcg : 0 < c.toRowSpec.guard := Nat.zero_lt_succ _
    cases b
    · exact hcg.trans_le (hgl.trans hw.2.1)
    · exact hcg.trans_le (hgl.trans hw.2.2.1)
  have hx : X+1 = r v false := Nat.sub_add_cancel (positive false)
  have hy : Y+1 = r v true := Nat.sub_add_cancel (positive true)
  obtain ⟨d, hs, hd⟩ := exists_capacity rc hw
  have hs' : isCapacity c.toRowSpec (X+1) (Y+1) d := by rw [hx,hy]; exact hs
  have cc : c.capacity1 X Y = d+1 := capacity1_eq hs'
  have ws := target_weaken_same ord ((hs d).2 le_rfl)
  obtain ⟨w, hwc, hwd⟩ := exists_capacity ra ws
  have hwc' : isCapacity a.toRowSpec (X+1) (Y+1) w := by rw [hx,hy]; exact hwc
  have cw : a.capacity1 X Y = w+1 := capacity1_eq hwc'
  have capIff : isCapacity a.toRowSpec (r v false) (r v true) d ↔ w = d := by
    constructor
    · intro h
      have wd := (h w).1 ((hwc w).2 le_rfl)
      omega
    · rintro rfl; exact hwc
  let need := fun b => a.need d (r v (!b)-1)+1
  have hn (b : Bool) :
      needed (a.toRowSpec.lower d) (a.toRowSpec.upper d) (r v (!b)) = some (need b) := by
    have eq := Nat.sub_add_cancel (positive (!b))
    have hlow : a.toRowSpec.lower d ≤ r v (!b) := by cases b <;> first | exact ws.2.1 | exact ws.2.2.1
    have le : a.lo d ≤ r v (!b)-1 := by change a.lo d+1 ≤ r v (!b) at hlow; omega
    have hh := needed_eq_need a d _ le
    rw [eq] at hh
    exact hh
  have old := row_loss_count H height input ra rc ord (Nat.zero_lt_succ _) gb v 3014 hD wins d hs need hn
  have nNext : next.any (fun e => e.guard == c.guard && c.capacity1 X Y ≤ e.capacity1 X Y) = false := by
    cases next with
    | none => rfl
    | some e =>
      simp only [Option.any_some, Bool.and_eq_false_iff]
      by_cases he : e.guard=c.guard
      · right
        have nc := capacity_discard (A:=A) (c:=c.toRowSpec) (next:=e.toRowSpec)
          (show c.toRowSpec.guard = e.toRowSpec.guard by simp [Entry.toRowSpec,he])
          (rn e (by simp)) hd (excluded e (by simp) he)
        have nx := cap_le_next_contradiction (x:=X) (y:=Y) (rn e (by simp))
          (by rw [hx,hy]; exact nc)
        rw [cc]
        simp only [decide_eq_false_iff_not]
        omega
      · left; simpa using he
  change _ ≤ C * lossAt P a c next X Y
  change _ ≤ C * P.down (need false-1) (r v false-1) +
    C * P.down (need true-1) (r v true-1) +
    (if isCapacity a.toRowSpec (r v false) (r v true) d then
      (3014-d)*(C*P.up (c.toRowSpec.guard-1) (a.toRowSpec.guard-1)) else 0) at old
  apply old.trans
  unfold lossAt
  dsimp only
  rw [nNext,cc,cw]
  simp only [Nat.add_sub_cancel, Bool.or_false, beq_iff_eq,
    Nat.add_right_cancel_iff, Nat.add_one_ne_zero]
  change _ ≤ C * (P.down (a.need d Y) X + P.down (a.need d X) Y +
    (if w=d then (3014-d)*P.up c.guard a.guard else 0))
  simp only [capIff]
  by_cases he : w=d <;>
    simp [he,need,X,Y,Entry.toRowSpec,Nat.mul_add,Nat.mul_left_comm,Nat.mul_assoc]

end Lean214.Numeric

/- Source module: ProfileCount. -/

namespace Lean214

open scoped BigOperators

noncomputable def childRanks {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) (v : Fin N) (b : Bool) : ℕ :=
  rankAt a recipes d (childInput x v b)

theorem rankAt_succ_eq {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) :
    rankAt a recipes (d + 1) x = gateRank a (recipes d) (childRanks a recipes x) := rfl

/-- Flipping a tree coordinate affects exactly one child input. -/
theorem childRanks_flip {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) (w v : Fin N) (c b : Bool) (p : Coord N d) :
    childRanks a recipes (flip x {(coordSuccEquiv (N := N) (d := d)).symm ((w,c),p)}) v b =
      if v = w ∧ b = c then rankAt a recipes d (flip (childInput x v b) {p})
      else childRanks a recipes x v b := by
  unfold childRanks
  change rankAt a recipes d (childInput (flip x {(Fin.cons w p.1, Fin.cons c p.2)}) v b) = _
  rw [childInput_flip_singleton]
  split <;> rfl

/-- Charge the coordinates of an event through a finite collection of local
event sets. Several charges may cover the same coordinate. -/
theorem card_le_sum_of_cover {I L : Type*} [DecidableEq I] (events : Finset I)
    (labels : Finset L) (charge : L → Finset I)
    (cover : ∀ p ∈ events, ∃ l ∈ labels, p ∈ charge l) :
    events.card ≤ ∑ l ∈ labels, (charge l).card := by
  have h : events ⊆ labels.biUnion charge := fun p hp => Finset.mem_biUnion.mpr (cover p hp)
  exact (Finset.card_le_card h).trans Finset.card_biUnion_le

/-- Counting an event after assigning a cost set of leaf flips to each socket. -/
theorem card_le_socket_sum {N d : ℕ} (events : Finset (Coord N (d + 1)))
    (charge : (Fin N × Bool) → Finset (Coord N d))
    (cover : ∀ v b p, (coordSuccEquiv (N := N) (d := d)).symm ((v,b),p) ∈ events →
      p ∈ charge (v,b)) :
    events.card ≤ ∑ s : Fin N × Bool, (charge s).card := by
  let e := coordSuccEquiv (N := N) (d := d)
  let embed (s : Fin N × Bool) : Coord N d ↪ Coord N (d + 1) :=
    ⟨fun p => e.symm (s,p), fun p q h => congrArg Prod.snd (e.symm.injective h)⟩
  have h := card_le_sum_of_cover events Finset.univ (fun s => (charge s).map (embed s)) ?_
  · simpa only [Finset.card_map] using h
  · intro p hp
    rcases hEq : e p with ⟨⟨v,b⟩,q⟩
    have hp' : e.symm ((v,b),q) = p := by rw [← hEq]; exact e.symm_apply_apply _
    refine ⟨(v,b), Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
    exact ⟨q, cover v b q (hp' ▸ hp), hp'⟩

end Lean214

/- Source module: TransferLossLift. -/

namespace Lean214.Transfer

open scoped Classical
set_option maxHeartbeats 300000

/-- Forgetting every winner at a parent's weak level necessarily destroys
this particular row. The changed tree coordinate decomposes as the child-slot
coordinate and the coordinate inside that slot. -/
theorem falling_le_row_losses {N k d : Nat} (A : Arena N)
    (recipes : Nat → Fin k → RowSpec) (x : Coord N (d+1) → Bool)
    (i : Fin k) (v : Fin N) :
    (falling (rankAt A recipes (d+1)) x i).card ≤
      ((Finset.univ : Finset ((Fin N × Bool) × Coord N d)).filter fun z : (Fin N × Bool) × Coord N d =>
        ¬rowWins A (recipes d i) (postAt (rankAt A recipes d) (childInput x) z.1 z.2) v).card := by
  classical
  let e := coordSuccEquiv (N:=N) (d:=d)
  apply Finset.card_le_card_of_injOn e _ (fun _ _ _ _ eq => e.injective eq)
  intro z hz
  rcases eh : e z with ⟨⟨p,b⟩,j⟩
  have hz' : rankAt A recipes (d+1) (@flip _ (Classical.decEq _) x {z}) < i.val+1 :=
    (Finset.mem_filter.mp hz).2
  have eqFlip : @flip _ (Classical.decEq _) x {z} = flip x {z} := by
    exact congrArg (fun dec : DecidableEq (Coord N (d+1)) => @flip _ dec x {z}) (Subsingleton.elim _ _)
  rw [eqFlip] at hz' 
  have zeq : z = e.symm ((p,b),j) := by rw [←eh,e.symm_apply_apply]
  rw [zeq,rankAt_succ_eq] at hz'
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun hw => hz'.not_ge (le_gateRank_of_wins _ _ _ i ⟨v,?_⟩)⟩
  have meq : postAt (rankAt A recipes d) (childInput x) (p,b) j =
      childRanks A recipes (flip x {e.symm ((p,b),j)}) := by
    funext w t
    change _ = childRanks A recipes (flip x {coordSuccEquiv.symm ((p,b),j)}) w t
    rw [childRanks_flip]
    simp only [postAt, Prod.mk.injEq, childRanks]
  rw [←meq]
  exact hw

end Lean214.Transfer

/- Source module: TransferLossStage. -/

namespace Lean214

open Transfer Numeric
open scoped Classical
set_option maxHeartbeats 2000000

/-- Every certified downward cell bounds actual loss coordinates in the
published 22-level recurrence, with any common multiplier on the input profile. -/
theorem loss_stage_checked {N : Nat} (A : Arena N)
    (socketBound : ∀ v, (guardSockets A v).card ≤ 3014)
    (d C code amount : Nat) (chk : lossOK (d%4) code amount = true)
    (hij : code/2/22 ≤ code/2%22) (hj : code/2%22 < 22)
    (nextValid : code%2=1 → code/2%22+1 < 22)
    (H : BoundsProfile 22 (rankAt A recipes214 d)
      (fun i j => C*(pAt (d%4)).up i j) (fun i j => C*(pAt (d%4)).down i j))
    (x : Coord N (d+1) → Bool) (high : code/2%22+1 ≤ rankAt A recipes214 (d+1) x)
    (shell : code%2=1 → rankAt A recipes214 (d+1) x = code/2%22+1) :
    (falling (rankAt A recipes214 (d+1)) x (code/2/22)).card ≤ C*amount := by
  classical
  let i : Fin 22 := ⟨code/2/22,hij.trans_lt hj⟩
  let j : Fin 22 := ⟨code/2%22,hj⟩
  let t := d%4
  let a := entry t i.val
  let c := entry t j.val
  let nx := if code%2==1 then some (entry t (j.val+1)) else none
  let r := childRanks A recipes214 x
  have gw : levelWins A (recipes214 d j) r :=
    (levelWins_iff_le_gateRank A (recipes214 d) (recipes214_nested A d) r j).2 high
  obtain ⟨v,gv⟩ := gw
  have rn : ∀ s ∈ nx, Regular s.toRowSpec := by
    intro s hs
    by_cases odd : code%2 = 1
    · have eq : entry t (j.val+1) = s := by simpa [nx,odd] using hs
      subst s
      exact recipes214_regular d ⟨j.val+1,nextValid odd⟩
    · simp [nx,odd] at hs
  have excluded : ∀ s ∈ nx, s.guard = c.guard →
      ¬ rowWins A s.toRowSpec r v := by
    intro s hs _ win
    by_cases odd : code%2=1
    · have eq : entry t (j.val+1) = s := by simpa [nx,odd] using hs
      subst s
      let z : Fin 22 := ⟨j.val+1,nextValid odd⟩
      have hz : z.val+1 ≤ gateRank A (recipes214 d) r :=
        le_gateRank_of_wins A _ r z ⟨v,win⟩
      have hsh : gateRank A (recipes214 d) r = j.val+1 := shell odd
      change j.val+1+1 ≤ _ at hz
      omega
    · simp [nx,odd] at hs
  have guard : a.guard < 22 := by
    have ok := recipes214_valid d i
    have aa := (recipes214_regular d i).above_guard 0 (Nat.zero_le _)
    change a.guard+1 ≤ a.lo 0+1 at aa
    have oo := ok.lower_zero_le
    change a.lo 0+1 ≤ 22 at oo
    omega
  let X := r v false-1
  let Y := r v true-1
  have hX : X < 22 := by
    have hh := rankAt_le A recipes214 d (childInput x v false)
    change rankAt A recipes214 d (childInput x v false)-1 < 22
    omega
  have hY : Y < 22 := by
    have hh := rankAt_le A recipes214 d (childInput x v true)
    change rankAt A recipes214 d (childInput x v true)-1 < 22
    omega
  have num : lossAt (pAt t) a c nx X Y ≤ amount := by
    by_cases hxy : X≤Y
    · exact lossOK_bound chk hxy hY
    · rw [lossAt_comm]
      exact lossOK_bound chk (Nat.le_of_not_ge hxy) hX
  have cnt := row_loss_le_lossAt C H (rankAt_le A recipes214 d) (childInput x)
    (recipes214_regular d i) (recipes214_regular d j) (recipes214_entries d i j hij)
    guard v (socketBound v) gv nx rn excluded
  exact (falling_le_row_losses A recipes214 x i v).trans (cnt.trans (Nat.mul_le_mul_left C num))

end Lean214

/- Source module: TransferLossSlots. -/

namespace Lean214.Transfer

/-- One socket per outgoing arrow, plus the second socket of each maximum guard. -/
theorem guardSockets_card {N : Nat} (A : Arena N) (v : Fin N) :
    (guardSockets A v).card = (A.arrows v).card +
      ((A.arrows v).filter fun w => A.selector v w = none).card := by
  classical
  let p : Fin N ↪ (Fin N × Bool) :=
    ⟨fun w => (w,(A.selector v w).getD false),fun _ _ h => congrArg Prod.fst h⟩
  let e : Fin N ↪ (Fin N × Bool) :=
    ⟨fun w => (w,true),fun _ _ h => congrArg Prod.fst h⟩
  let core := (A.arrows v).map p
  let extra := ((A.arrows v).filter (fun w => A.selector v w = none)).map e
  have core_mem (w : Fin N) (b : Bool) : (w,b) ∈ core ↔
      w ∈ A.arrows v ∧ (A.selector v w).getD false = b := by
    constructor
    · rintro h
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp h
      have h1 : u=w := congrArg Prod.fst eq
      subst u
      exact ⟨hu,congrArg Prod.snd eq⟩
    · rintro ⟨hw,eq⟩; exact Finset.mem_map.mpr ⟨w,hw,Prod.ext rfl eq⟩
  have extra_mem (w : Fin N) (b : Bool) : (w,b) ∈ extra ↔
      (w ∈ A.arrows v ∧ A.selector v w = none) ∧ true = b := by
    constructor
    · intro h
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp h
      have h1 : u=w := congrArg Prod.fst eq
      subst u
      exact ⟨Finset.mem_filter.mp hu,congrArg Prod.snd eq⟩
    · rintro ⟨hu,eq⟩; exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr hu,Prod.ext rfl eq⟩
  have dis : Disjoint core extra := by
    rw [Finset.disjoint_left]
    rintro ⟨w,b⟩ hc he
    have h := ((core_mem w b).1 hc).2
    obtain ⟨⟨_,hn⟩,rfl⟩ := (extra_mem w b).1 he
    simp [hn] at h
  have eql : guardSockets A v = core ∪ extra := by
    ext ⟨w,b⟩
    simp only [mem_guardSockets,Finset.mem_union,core_mem,extra_mem,canRead]
    cases hs : A.selector v w <;> cases b <;> simp
  rw [eql, Finset.card_union_of_disjoint dis]
  simp only [core,extra,Finset.card_map]

end Lean214.Transfer

/- Source module: TransferRows. -/

namespace Lean214.Transfer

/-- Socket that reads the maximal input in the initial state; every guard
repair at this head must occur here. -/
def chosen (sel : Option Bool) (x : Bool → Nat) : Bool :=
  match sel with
  | some b => b
  | none => if x false < x true then true else false

theorem chosen_of_drop {sel : Option Bool} {x y : Bool → Nat} {b : Bool} {g : Nat}
    (one : ∀ t, t ≠ b → x t = y t) (before : g ≤ readGuard sel x)
    (after : readGuard sel y < g) : chosen sel x = b := by
  cases sel with
  | some t =>
    change t = b
    by_contra h
    have he := one t h
    change g ≤ x t at before
    change y t < g at after
    omega
  | none =>
    change g ≤ max (x false) (x true) at before
    change max (y false) (y true) < g at after
    rw [le_max_iff] at before
    rw [max_lt_iff] at after
    cases b with
    | false =>
      have he := one true (by decide)
      have h : ¬ x false < x true := by omega
      simp [chosen,h]
    | true =>
      have he := one false (by decide)
      have h : x false < x true := by omega
      simp [chosen,h]

/-- Every actual external repair chooses precisely the deterministic frozen
selector at its head, including a within-group test of a maximum. -/
theorem external_repair_chosen {N : Nat} {A : Arena N} {c : RowSpec}
    (rc : Regular c) {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (vp : v ≠ p)
    (before : ¬rowWins A c x v) (after : rowWins A c y v) :
    chosen (A.selector v p) (x p) = b := by
  rw [wins_iff_target] at before after
  have eq : x v = y v := funext fun t => one v t (Or.inl vp)
  rw [←eq] at after
  let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
  let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
  have away : ∀ w ∈ A.arrows v, w ≠ p → X w = Y w := by
    intro w _ h
    have eq : x w = y w := funext fun t => one w t (Or.inl h)
    simp [X,Y,eq]
  obtain ⟨_,hx,hy,_,_,_⟩ := guard_gain rc.lower_mono rc.upper_mono away before after
  exact chosen_of_drop (fun t ht => one p t (Or.inr ht)) hx hy

def isOwn {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  d ≤ c.quota ∧ ¬ rowWins A c x v ∧ c.lower d ≤ max (x v false) (x v true)

def isGuard {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  1 ≤ d ∧ target c.quota c.lower c.upper (d-1) (x v false) (x v true)

def isHigh {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  c.guard ≤ min (x v false) (x v true) ∧ (isOwn A c x v ∨ isGuard A c x v)

theorem guard_high {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (rc : Regular c) (hg : isGuard A c x v) : isHigh A c x v := by
  have ht := hg.2
  have hcut := rc.above_guard _ ht.1
  exact ⟨le_min (hcut.trans ht.2.1) (hcut.trans ht.2.2.1),Or.inr hg⟩

theorem high_active {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (h : isHigh A c x v) (sel : Option Bool) : c.guard ≤ readGuard sel (x v) := by
  obtain ⟨hx,hy⟩ := le_min_iff.mp h.1
  cases sel with
  | none => exact le_trans hx (le_max_left _ _)
  | some b => cases b <;> assumption

/-- All arrows with high heads are part of the initial set of failed guards. -/
theorem internal_outdegree_le {N : Nat} {A : Arena N} {c : RowSpec}
    {x : Fin N → Bool → Nat} {H : Finset (Fin N)}
    (hH : ∀ w ∈ H, isHigh A c x w) (v : Fin N) :
    ((A.arrows v) ∩ H).card ≤ failCount A c x v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hv,hh⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_filter.mpr ⟨hv,high_active (hH w hh) _⟩

/-- Number of failed guard incidences from a source to rows outside H. -/
theorem external_failure_count {N : Nat} {A : Arena N} {c : RowSpec}
    {x : Fin N → Bool → Nat} {H : Finset (Fin N)}
    (hH : ∀ w ∈ H, isHigh A c x w) (v : Fin N) :
    (((A.arrows v).filter (fun w => c.guard ≤ readGuard (A.selector v w) (x w))) \ H).card =
    failCount A c x v - ((A.arrows v) ∩ H).card := by
  let F := (A.arrows v).filter (fun w => c.guard ≤ readGuard (A.selector v w) (x w))
  change (F \ H).card = F.card - _
  have h : F ∩ H = A.arrows v ∩ H := by
    ext w
    simp only [F,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,high_active (hH w h.2) _⟩,h.2⟩⟩
  rw [Finset.card_sdiff, Finset.inter_comm H F, h]

/-- Every guard arrow in the set below charges one socket, so the number
of distinct charged sockets at the same head is bounded by its number
of incoming guard-source arrows and by two. -/
theorem charged_sockets_le {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat)
    (G : Finset (Fin N)) (p : Fin N) :
    let incoming := G.filter (fun v => p ∈ A.arrows v)
    let active := incoming.image (fun v => chosen (A.selector v p) (x p))
    active.card ≤ min 2 incoming.card := by
  dsimp only
  apply le_min
  · have bound := Finset.card_le_card (Finset.subset_univ ((G.filter (fun v => p ∈ A.arrows v)).image
       (fun v => chosen (A.selector v p) (x p))))
    have two : (Finset.univ : Finset Bool).card = 2 := by decide
    simpa only [two] using bound
  · exact Finset.card_image_le

/-- Fixing a single physical socket partitions all possible rising flips into
its own promotions and the decreasing-guard charge. Each charge in the
second alternative comes from the actual set of incoming guard sources. -/
theorem locate_rise {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    let a := recipe i; let c := recipe j
    (isOwn A c x p ∧
      ∃ n, needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n ∧
        x p b < n ∧ n ≤ y p b) ∨
    (∃ v, isGuard A c x v ∧ p ∈ A.arrows v ∧ chosen (A.selector v p) (x p) = b ∧
      a.guard ≤ x p b ∧ y p b < c.guard) := by
  dsimp only
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have w0 : ¬rowWins A (recipe i) x v :=
    fun h => before.not_ge (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  have sn : ¬rowWins A (recipe j) x v := fun h => w0 (rowWins_weaken ra ord h)
  obtain h | h := row_gain_classification ra rc ord one w0 hv
  · rcases h with ⟨rfl,hd,hm,hn⟩
    refine Or.inl ⟨⟨hd,sn,?_⟩,hn⟩
    cases b with
    | false => exact hm.trans (le_max_right _ _)
    | true => exact hm.trans (le_max_left _ _)
  · rcases h with ⟨vp,mem,hx,hy,hd,_,ht⟩
    exact Or.inr ⟨v,⟨hd,ht⟩,mem,external_repair_chosen rc one vp sn hv,hx,hy⟩

end Lean214.Transfer

/- Source module: TransferCover. -/

namespace Lean214.Transfer
open scoped BigOperators Classical

def lowSide {N : Nat} (x : Fin N → Bool → Nat) (v : Fin N) (g : Nat) : Bool :=
  if x v false < g then false else true

theorem needed_lower {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ n := by
  unfold needed at h
  split at h
  · exact le_of_eq (Option.some.inj h)
  · split at h
    · exact htu.trans_eq (Option.some.inj h)
    · contradiction

theorem needed_mate {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ m := by
  unfold needed at h
  split at h
  · exact htu.trans (by assumption)
  · split at h
    · assumption
    · contradiction

theorem only_low_socket {N : Nat} {A : Arena N} {c : RowSpec} (rc : Regular c)
    {x : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (own : isOwn A c x p) (low : ¬ isHigh A c x p) {n : Nat}
    (req : needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n) :
    b = lowSide x p c.guard ∧ x p b < c.guard ∧ c.lower (failCount A c x p) ≤ n := by
  have hd := own.1
  have ord := rc.ordered _ hd
  have lb := needed_lower ord req
  have ma := (rc.above_guard _ hd).trans (needed_mate ord req)
  have below : ¬ c.guard ≤ min (x p false) (x p true) := fun h => low ⟨h,Or.inl own⟩
  have lo : x p b < c.guard := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] at ma <;> rw [le_min_iff] at below <;> omega
  refine ⟨?_,lo,lb⟩
  cases b with
  | false => simp [lowSide,lo]
  | true =>
    have h : ¬x p false < c.guard := by simpa using Nat.not_lt_of_ge ma
    simp [lowSide,h]

theorem chosen_value (s : Option Bool) (x : Bool → Nat) :
    x (chosen s x) = readGuard s x := by
  cases s with
  | some => rfl
  | none =>
    by_cases h : x false < x true
    · simp [chosen,readGuard,h,max_eq_right h.le]
    · simp [chosen,readGuard,h,max_eq_left (Nat.le_of_not_gt h)]

/-- A leaf coordinate, tagged by its unique containing socket. -/
def lifted {I : Type*} {N : Nat} (s : Fin N × Bool) (T : Finset I) : Finset ((Fin N × Bool) × I) :=
  T.map ⟨fun k => (s,k), fun _ _ e => congrArg Prod.snd e⟩

theorem mem_lifted {I : Type*} {N : Nat} {s : Fin N × Bool} {T : Finset I} {u : I} (h : u ∈ T) :
    (s,u) ∈ lifted s T := Finset.mem_map.mpr ⟨u,h,rfl⟩

section
variable {N k : Nat} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Arena N) (R : Fin k → RowSpec) (x : Fin N → Bool → Nat)
variable (future : (Fin N × Bool) → I → Fin N → Bool → Nat)
variable (i j : Fin k)

/-- All actual rising parent coordinates in the direct product presentation. -/
noncomputable def parentRises : Finset ((Fin N × Bool) × I) :=
  Finset.univ.filter fun s => j.val+1 ≤ gateRank A R (future s.1 s.2)

noncomputable def lowCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter fun p => isOwn A c x p ∧ ¬ isHigh A c x p

noncomputable def highCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isHigh A c x)

noncomputable def guardCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isGuard A c x)

noncomputable def downLeaf (a c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  Finset.univ.filter fun u => a.guard ≤ x p b ∧ future (p,b) u p b < c.guard

noncomputable def lowLeaf (c : RowSpec) (p : Fin N) : Finset I :=
  let b := lowSide x p c.guard
  Finset.univ.filter fun u => x p b < c.guard ∧
    c.lower (failCount A c x p) ≤ future (p,b) u p b

noncomputable def ownLeaf (c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  let d := failCount A c x p
  Finset.univ.filter fun u => isOwn A c x p ∧
    ∃ n, needed (c.lower d) (c.upper d) (x p (!b)) = some n ∧
      x p b < n ∧ n ≤ future (p,b) u p b

noncomputable def hitSockets (c : RowSpec) (p : Fin N) : Finset Bool :=
  ((guardCandidates A x c).filter (fun v => p ∈ A.arrows v)).image
    (fun v => chosen (A.selector v p) (x p))

noncomputable def externalHeads (c : RowSpec) (v : Fin N) : Finset (Fin N) :=
  ((A.arrows v).filter fun w => c.guard ≤ readGuard (A.selector v w) (x w)) \ highCandidates A x c

/-- Set containment underlying all high/low/guard incidence accounting. One
family per low row; at most two target and hit sockets per high row; remaining
falls grouped by their guard source, one socket per failed external arrow. -/
theorem gain_cover
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1) :
    let a := R i; let c := R j
    let L := lowCandidates A x c; let H := highCandidates A x c; let G := guardCandidates A x c
    parentRises A R future j ⊆
      (L.biUnion fun p => lifted (p,lowSide x p c.guard) (lowLeaf A x future c p)) ∪
      (H.biUnion fun p =>
        ((Finset.univ : Finset Bool).biUnion fun b => lifted (p,b) (ownLeaf A x future c p b)) ∪
        ((hitSockets A x c p).biUnion fun b => lifted (p,b) (downLeaf x future a c p b))) ∪
      (G.biUnion fun v => (externalHeads A x c v).biUnion fun p =>
        let b := chosen (A.selector v p) (x p)
        lifted (p,b) (downLeaf x future a c p b)) := by
  dsimp only
  rintro ⟨⟨p,b⟩,u⟩ hu
  have after := (Finset.mem_filter.mp hu).2
  rcases locate_rise ra rc ord hnest (one p b u) start after with own | guard
  · rcases own with ⟨hp,n,hn,old,newR⟩
    apply Finset.mem_union.mpr
    left
    by_cases hh : isHigh A (R j) x p
    · apply Finset.mem_union.mpr; right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
          mem_lifted (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,n,hn,old,newR⟩)⟩))⟩
    · obtain ⟨be,bl,ltg⟩ := only_low_socket rc hp hh hn
      apply Finset.mem_union.mpr; left
      refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hh⟩,?_⟩
      rw [←be]
      apply mem_lifted
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [←be] using bl, by simpa [←be] using ltg.trans newR⟩
  · rcases guard with ⟨v,hg,arc,sel,old,newR⟩
    have gg : v ∈ guardCandidates A x (R j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    have dmem : u ∈ downLeaf x future (R i) (R j) p b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,newR⟩
    by_cases hh : p ∈ highCandidates A x (R j)
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hh,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b,?_,mem_lifted dmem⟩))⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨gg,arc⟩,sel⟩
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨v,gg, Finset.mem_biUnion.mpr ⟨p,?_,?_⟩⟩
      · apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨arc,?_⟩,hh⟩
        rw [← chosen_value,sel]
        exact ord.cutoff.trans old
      · rw [sel]
        exact mem_lifted dmem

/-- Count the three families without requiring disjointness between charges. -/
theorem gain_card
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1) :
    let a := R i; let c := R j
    (parentRises A R future j).card ≤
      (∑ p ∈ lowCandidates A x c, (lowLeaf A x future c p).card) +
      (∑ p ∈ highCandidates A x c,
        ((∑ b : Bool, (ownLeaf A x future c p b).card) +
        (∑ b ∈ hitSockets A x c p, (downLeaf x future a c p b).card))) +
      ∑ v ∈ guardCandidates A x c, ∑ p ∈ externalHeads A x c v,
        (downLeaf x future a c p (chosen (A.selector v p) (x p))).card := by
  dsimp only
  have subset := gain_cover A R x future i j one ra rc ord hnest start
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_biUnion_le.trans (by simp [lifted])
    · apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro p _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add <;> exact Finset.card_biUnion_le.trans (by simp [lifted])
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    exact Finset.card_biUnion_le.trans (by simp [lifted])

end
end Lean214.Transfer

/- Source module: TransferPrices. -/

namespace Lean214.Transfer

open Numeric
open scoped BigOperators Classical

theorem target_shift {c : Entry} {x y d : Nat} :
    target c.toRowSpec.quota c.toRowSpec.lower c.toRowSpec.upper d (x+1) (y+1) ↔
      c.accepts d x y = true := by
  simp [target,meets,Entry.toRowSpec,Entry.accepts,le_min_iff,le_max_iff,and_assoc]

theorem need_shift {c : Entry} {d y n : Nat}
    (hn : needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (y+1) = some n) :
    c.need d y+1 = n := by
  unfold needed at hn
  simp only [Entry.toRowSpec,Nat.add_le_add_iff_right] at hn
  by_cases h : c.hi d ≤ y
  · simpa [h,Entry.need] using hn
  · by_cases t : c.lo d ≤ y
    · simpa [h,t,Entry.need] using hn
    · simp [h,t] at hn

/-- Scalar rise term in Numeric.localHead. -/
def promoFee (p : Profile) (c : Entry) (pos : Bool) (own mate d : Nat) : Nat :=
  let dest := c.need d mate
  if pos && own < dest && dest < 22 then p.up (own+1) dest else 0

/-- Scalar drop term in Numeric.localHead. -/
def dropFee (p : Profile) (a c : Entry) (own : Nat) : Nat :=
  if a.guard ≤ own then p.down c.guard own else 0

section
variable {I : Type} [Fintype I] [decI : DecidableEq I] {N : Nat}
variable {A : Arena N} {rank : (I → Bool) → Nat}
variable (input : Fin N → Bool → I → Bool)
variable (p : Profile) (C : Nat)
variable (H : BoundsProfile 22 rank (fun i j => C*p.up i j) (fun i j => C*p.down i j))
variable (height : ∀ w, rank w ≤ 22)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

theorem lowLeaf_price (c : Entry) (v : Fin N) (rc : Regular c.toRowSpec)
    (hh : v ∈ lowCandidates A X c.toRowSpec) :
    (lowLeaf A X Y c.toRowSpec v).card ≤ C*lowFee p c (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let b := lowSide X v c.toRowSpec.guard
  let d := failCount A c.toRowSpec X v
  let F := lowLeaf A X Y c.toRowSpec v
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have hv := (Finset.mem_filter.mp hh).2.1
    have dq : d ≤ c.quota := hv.1
    have hc : c.guard ≤ c.lo d := by exact Nat.le_of_succ_le_succ (rc.above_guard d dq)
    have mem : ∀ w ∈ F, rank (input v b) < c.guard+1 ∧ c.lo d+1 ≤ rank (flip (input v b) {w}) := by
      intro w hw
      simpa only [F,lowLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,b,d,
        Entry.toRowSpec] using hw
    have hlow := (mem u hu).1
    have hdest := (mem u hu).2.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.lo d) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ hc (by omega) hlow)
    change F.card ≤ C*lowFee p c d
    simpa [lowFee,dq] using bd
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem downLeaf_price (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    {z : Nat} (hz : rank (input v b) = z+1) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*dropFee p a c z := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  have mem : ∀ t ∈ F, a.guard ≤ z ∧ rank (flip (input v b) {t}) < c.guard+1 := by
    intro w hw
    simpa only [F,downLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,
      Entry.toRowSpec,hz,Nat.add_le_add_iff_right] using hw
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have ha := (mem w hw).1
    have hid : c.guard ≤ z := (Nat.le_of_succ_le_succ ord.cutoff).trans ha
    have sub : F ⊆ falling rank (input v b) c.guard := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have hbound := height (input v b)
    have bd := (Finset.card_le_card sub).trans (H.2 _ _ _ hid (by omega) hz)
    simpa [dropFee,ha] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- The generic outside guard charge uses the tail supremum of the exact loss profile. -/
theorem downLeaf_tail (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*p.tail c.guard a.guard := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have act : a.guard+1 ≤ rank (input v b) := (Finset.mem_filter.mp hu).2.1
    let z := rank (input v b)-1
    have eqz : rank (input v b) = z+1 := by dsimp [z]; omega
    have ha : a.guard ≤ z := by omega
    have zmax := height (input v b)
    have bd := downLeaf_price input p C H height a c v b ord eqz
    change F.card ≤ C*dropFee p a c z at bd
    rw [dropFee,if_pos ha] at bd
    apply bd.trans (Nat.mul_le_mul_left _ ?_)
    unfold Profile.tail
    have ht := le_maxN (fun t => p.down c.guard (a.guard+t)) (n := 22-a.guard)
      (i := z-a.guard) (by omega)
    simpa only [Nat.add_sub_of_le ha] using ht
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem ownLeaf_price (c : Entry) (v : Fin N) (b : Bool) {own mate : Nat}
    (ho : rank (input v b) = own+1) (hm : rank (input v (!b)) = mate+1)
    (pos : Bool) (elig : isOwn A c.toRowSpec X v → pos = true) :
    (ownLeaf A X Y c.toRowSpec v b).card ≤
      C*promoFee p c pos own mate (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := ownLeaf A X Y c.toRowSpec v b
  let d := failCount A c.toRowSpec X v
  change F.card ≤ C*promoFee p c pos own mate d
  have mem : ∀ t ∈ F, pos = true ∧ own < c.need d mate ∧
      c.need d mate+1 ≤ rank (flip (input v b) {t}) := by
    intro w hw
    obtain ⟨isP,n,hn,hx,hy⟩ := (Finset.mem_filter.mp hw).2
    change needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (rank (input v (!b))) = some n at hn
    rw [hm] at hn
    have eqn : c.need d mate+1 = n := need_shift hn
    change rank (input v b) < n at hx
    have hy' : n ≤ rank (flip (input v b) {w}) := by simpa only [postAt,if_pos rfl,if_true] using hy
    exact ⟨elig isP,by omega,by omega⟩
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨flag,hlo,hhi⟩ := mem w hw
    have endRank := hhi.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.need d mate) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2.2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ (show own+1 ≤ c.need d mate by omega)
      (by omega) (by omega))
    simpa [promoFee,flag,hlo,show c.need d mate < 22 by omega] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end
end Lean214.Transfer

/- Source module: TransferHighPrice. -/

namespace Lean214.Transfer
open Numeric
open scoped BigOperators Classical

private def posFlag (c : Entry) (d x y : Nat) : Bool :=
  d ≤ c.quota && !(c.accepts d x y) && c.lo d ≤ max x y
private def guardFlag (c : Entry) (d x y : Nat) : Bool := 0 < d && c.accepts (d-1) x y
private def twoDrops (h x y : Nat) : Nat :=
  if h=0 then 0 else if h=1 then max x y else x+y

private theorem checker_sorted (p : Profile) (a c : Entry) (z : GainCert)
    (chk : chargeOK p a c z = true) {x y d h : Nat}
    (hx : c.guard ≤ x) (hxy : x ≤ y) (hy : y < 22) (hd : d ≤ c.quota+1) (hh : h < 3)
    (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    ((promoFee p c (posFlag c d x y) x y d + promoFee p c (posFlag c d x y) y x d +
        twoDrops h (dropFee p a c x) (dropFee p a c y) : Nat) : Int) ≤
      z.charge c.quota (guardFlag c d x y) d h := by
  let g := guardFlag c d x y
  let pos := posFlag c d x y
  let v : LocalHead := ⟨g,promoFee p c pos x y d+promoFee p c pos y x d,
      dropFee p a c x,dropFee p a c y⟩
  have hs : localHead p a c x y d = some v := by
    have use : (!pos && !g) = false := by
      rcases active with h|h
      · have h' : pos=true := h; simp [h']
      · have h' : g=true := h; simp [h']
    unfold localHead
    have select : (decide (d ≤ c.quota) && !c.accepts d x y && decide (c.lo d ≤ y)) = pos := by
      simp [pos,posFlag,max_eq_right hxy]
    simp [select,Nat.not_lt_of_ge hx,old,show (decide (0<d) && c.accepts (d-1) x y)=g from rfl,
      use,v,promoFee,dropFee]
  have B := @chargeOK_bound p a c z chk x y d h v hx hxy hy hd hh hs
  simpa only [v,LocalHead.fee,twoDrops,pos,g] using B

private theorem checker_unsorted (p : Profile) (a c : Entry) (z : GainCert)
    (chk : chargeOK p a c z = true) {x y d h : Nat}
    (hx : c.guard ≤ x) (hy : c.guard ≤ y) (bx : x<22) (by' : y<22)
    (hd : d ≤ c.quota+1) (hh : h < 3) (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    ((promoFee p c (posFlag c d x y) x y d + promoFee p c (posFlag c d x y) y x d +
        twoDrops h (dropFee p a c x) (dropFee p a c y) : Nat) : Int) ≤
      z.charge c.quota (guardFlag c d x y) d h := by
  rcases le_total x y with hxy|hyx
  · exact checker_sorted p a c z chk hx hxy by' hd hh old active
  · have acc (e : Entry) (r : Nat) : e.accepts r y x = e.accepts r x y := by
      simp only [Entry.accepts,min_comm y x,max_comm y x]
    have pos : posFlag c d y x = posFlag c d x y := by simp only [posFlag,acc,max_comm y x]
    have guard : guardFlag c d y x = guardFlag c d x y := by simp only [guardFlag,acc]
    have charge := checker_sorted p a c z chk hy hyx bx hd hh (by simpa only [acc] using old)
      (by simpa only [pos,guard] using active)
    rw [pos,guard] at charge
    simpa only [twoDrops,max_comm (dropFee p a c y),Nat.add_comm (dropFee p a c y),
      Nat.add_comm (promoFee p c (posFlag c d x y) y x d)] using charge

private theorem hit_price (S : Finset Bool) (h : Nat) (hc : S.card ≤ h)
    (f : Bool → Nat) : (∑ b ∈ S, f b) ≤ twoDrops h (f false) (f true) := by
  classical
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · have he : S = {false,true} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp [twoDrops,show h≠0 by omega,show h≠1 by omega]
  · have he : S = {false} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp only [Finset.sum_singleton,twoDrops,if_neg (by omega : h≠0)]
    split <;> omega
  · have he : S = {true} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp only [Finset.sum_singleton,twoDrops,if_neg (by omega : h≠0)]
    split <;> omega
  · have he : S = ∅ := by ext b; cases b <;> simp [hf,ht]
    simp [he]

private theorem sum_bool_nat (f : Bool → Nat) : ∑ b : Bool, f b = f false+f true := by
  have h : (Finset.univ : Finset Bool) = {false,true} := by ext b; cases b <;> simp
  rw [h]; simp

section
variable {N : Nat} {I : Type} [Fintype I] [DecidableEq I] {A : Arena N}
variable {rank : (I → Bool) → Nat} (input : Fin N → Bool → I → Bool)
variable (p : Profile) (C : Nat)
variable (H : BoundsProfile 22 rank (fun i j => C*p.up i j) (fun i j => C*p.down i j))
variable (height : ∀ w, rank w ≤ 22)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

/-- The positive numerical charge covers both own-socket leaf families and all
distinct incoming guard-hit sockets. This bound depends only on the row grade,
its guard-repair flag, and the upper bound on the number of hit sockets. -/
theorem high_row_price (a c : Entry) (z : GainCert) (v : Fin N) (h : Nat)
    (ra : Regular a.toRowSpec) (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    (chk : chargeOK p a c z = true) (old : ¬rowWins A a.toRowSpec X v)
    (high : isHigh A c.toRowSpec X v)
    (hit : (hitSockets A X c.toRowSpec v).card ≤ h) (hh : h < 3) :
    let d := failCount A c.toRowSpec X v
    let guard := decide (isGuard A c.toRowSpec X v)
    0 ≤ z.charge c.quota guard d h ∧
      ((∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) +
       (∑ b ∈ hitSockets A X c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card)) ≤
      C*(z.charge c.quota guard d h).toNat := by
  classical
  dsimp only
  let d := failCount A c.toRowSpec X v
  let u (b : Bool) := rank (input v b)-1
  have strong (b : Bool) : c.guard+1 ≤ rank (input v b) := by
    have hs := le_min_iff.mp high.1
    cases b <;> first | exact hs.1 | exact hs.2
  have value (b : Bool) : rank (input v b) = u b + 1 := by
    have := strong b; dsimp [u]; omega
  have lower (b : Bool) : c.guard ≤ u b := by have := strong b; have := value b; omega
  have upper (b : Bool) : u b < 22 := by have := height (input v b); have := value b; omega
  have compat (e : Entry) (t : Nat) :
      e.accepts t (u false) (u true) = true ↔
      target e.quota e.toRowSpec.lower e.toRowSpec.upper t (rank (input v false)) (rank (input v true)) := by
    rw [value false,value true]; exact target_shift.symm
  have weakBad : a.accepts d (u false) (u true) = false := by
    cases e : a.accepts d (u false) (u true) with
    | false => rfl
    | true =>
      exfalso; apply old; apply (wins_iff_target _ _ _ _).mpr
      exact target_mono_count ra.lower_mono ra.upper_mono
        (failures_antitone_cutoff ord.cutoff) ((compat a d).mp e)
  let pos := posFlag c d (u false) (u true)
  let gu := guardFlag c d (u false) (u true)
  have ownpos (ho : isOwn A c.toRowSpec X v) : pos = true := by
    obtain ⟨dq,en,tar⟩ := ho
    have cneg : c.accepts d (u false) (u true) = false := by
      cases e : c.accepts d (u false) (u true) with
      | false => rfl
      | true => exact (en ((wins_iff_target _ _ _ _).mpr ((compat c d).mp e))).elim
    change d ≤ c.quota at dq
    change c.lo d+1 ≤ max (rank (input v false)) (rank (input v true)) at tar
    rw [value false,value true] at tar
    have htar : c.lo d ≤ max (u false) (u true) := by omega
    simp [pos,posFlag,dq,cneg,htar]
  have guardiff : gu = true ↔ isGuard A c.toRowSpec X v := by
    unfold isGuard
    change (decide (0<d) && c.accepts (d-1) (u false) (u true)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,compat]
    rfl
  have geq : gu = decide (isGuard A c.toRowSpec X v) := by
    by_cases g : isGuard A c.toRowSpec X v
    · simpa [g] using guardiff.mpr g
    · cases eh : gu <;> simp_all
  have flags : pos = true ∨ gu = true := high.2.imp ownpos guardiff.mpr
  have hd : d ≤ c.quota+1 := by
    rcases high.2 with ho | hg
    · exact ho.1.trans (Nat.le_succ _)
    · have hn : 1≤d := hg.1
      have hq : d-1≤c.quota := hg.2.1
      omega
  let advance (b : Bool) := promoFee p c pos (u b) (u (!b)) d
  let drop (b : Bool) := dropFee p a c (u b)
  let pairFee := advance false + advance true + twoDrops h (drop false) (drop true)
  have fee : (pairFee : Int) ≤ z.charge c.quota gu d h :=
    checker_unsorted p a c z chk (lower false) (lower true) (upper false) (upper true) hd hh weakBad flags
  rw [geq] at fee
  have nonneg := (Int.natCast_nonneg pairFee).trans fee
  refine ⟨nonneg,?_⟩
  have ownall : (∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) ≤ C*(advance false+advance true) := by
    calc
      _ ≤ ∑ b : Bool, C*advance b := Finset.sum_le_sum
        (fun b _ => ownLeaf_price input p C H height c v b (value b) (value (!b)) pos ownpos)
      _ = _ := by rw [←Finset.mul_sum,sum_bool_nat]
  have fallall : (∑ b ∈ hitSockets A X c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card)
      ≤ C*twoDrops h (drop false) (drop true) := by
    calc
      _ ≤ ∑ b ∈ hitSockets A X c.toRowSpec v, C*drop b := Finset.sum_le_sum
        (fun b _ => downLeaf_price input p C H height a c v b ord (value b))
      _ ≤ _ := by rw [←Finset.mul_sum]; exact Nat.mul_le_mul_left _ (hit_price _ _ hit _)
  apply (Nat.add_le_add ownall fallall).trans
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (show pairFee ≤ (z.charge c.quota (decide (isGuard A c.toRowSpec X v)) d h).toNat by omega)

end
end Lean214.Transfer

/- Source module: Summation. -/

namespace Lean214

open scoped BigOperators

/-- Rows with cost index at most the given cutoff. -/
def budgetPrefix {α : Type*} (rows : Finset α) (d : α → ℕ) (q : ℕ) :
    Finset α := rows.filter fun v => d v ≤ q

private theorem budgetPrefix_succ {α : Type*} [DecidableEq α] (rows : Finset α) (d : α → ℕ) (q : ℕ) :
    budgetPrefix rows d (q + 1) =
      budgetPrefix rows d q ∪ (rows.filter fun v => d v = q + 1) := by
  classical
  ext v
  by_cases hv : v ∈ rows
  · simp only [budgetPrefix, Finset.mem_union, Finset.mem_filter, hv, true_and]
    omega
  · simp [budgetPrefix, hv]

private theorem budgetPrefix_disjoint {α : Type*} (rows : Finset α) (d : α → ℕ) (q : ℕ) :
    Disjoint (budgetPrefix rows d q) (rows.filter fun v => d v = q + 1) := by
  classical
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  simp only [budgetPrefix, Finset.mem_filter] at hv hw
  omega

/-- A prefix capacity of (K(2b+1)) prices at most (K) rows at index zero
and (2K) rows at each later index. The last-level slack is retained for induction. -/
theorem budgetPrefix_cost_with_slack {α : Type*} (rows : Finset α) (d : α → ℕ)
    (K : ℕ) (price : ℕ → ℤ) (hm : Antitone price) (q : ℕ)
    (hcap : ∀ b ≤ q, (budgetPrefix rows d b).card ≤ K * (2*b + 1)) :
    (∑ v ∈ budgetPrefix rows d q, price (d v)) +
      ((K : ℤ) * (2*q + 1) - (budgetPrefix rows d q).card) * price q ≤
      (K : ℤ) * price 0 + (2*K : ℤ) * ∑ b ∈ Finset.range q, price (b + 1) := by
  classical
  induction q with
  | zero =>
    have hc : ∀ v ∈ budgetPrefix rows d 0, price (d v) = price 0 := by
      intro v hv
      have hv0 := (Finset.mem_filter.mp hv).2
      have h : d v = 0 := by omega
      rw [h]
    rw [Finset.sum_congr rfl hc]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, mul_zero, zero_add, add_zero]
    ring_nf
    exact le_refl _
  | succ q ih =>
    have cap : (budgetPrefix rows d q).card ≤ K * (2*q + 1) :=
      hcap q (Nat.le_succ q)
    have hprev := ih fun b hb => hcap b (hb.trans (Nat.le_succ q))
    let same := rows.filter fun v => d v = q + 1
    have hconst : ∀ v ∈ same, price (d v) = price (q+1) :=
      fun v hv => congrArg price (Finset.mem_filter.mp hv).2
    have hfactor : 0 ≤ (K : ℤ) * (2 * (q : ℤ) + 1) -
        (budgetPrefix rows d q).card := by
      apply sub_nonneg.mpr
      exact_mod_cast cap
    have hmul := mul_le_mul_of_nonneg_left (hm (Nat.le_succ q)) hfactor
    have hsum : (∑ v ∈ budgetPrefix rows d q ∪ same, price (d v)) =
        (∑ v ∈ budgetPrefix rows d q, price (d v)) +
          (∑ v ∈ same, price (d v)) :=
      Finset.sum_union (budgetPrefix_disjoint rows d q)
    have hsame : (∑ v ∈ same, price (d v)) = (same.card : ℤ) * price (q+1) := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [budgetPrefix_succ, hsum, hsame,
      Finset.card_union_of_disjoint (budgetPrefix_disjoint rows d q), Finset.sum_range_succ]
    push_cast
    nlinarith only [hprev, hmul]

theorem budgetPrefix_cost {α : Type*} (rows : Finset α) (d : α → ℕ)
    (K : ℕ) (price : ℕ → ℤ) (hn : ∀ b, 0 ≤ price b) (hm : Antitone price) (q : ℕ)
    (hcap : ∀ b ≤ q, (budgetPrefix rows d b).card ≤ K * (2*b + 1)) :
    (∑ v ∈ budgetPrefix rows d q, price (d v)) ≤
      (K : ℤ) * price 0 + (2*K : ℤ) * ∑ b ∈ Finset.range q, price (b + 1) := by
  have cap : (budgetPrefix rows d q).card ≤ K * (2*q + 1) := hcap q le_rfl
  have hfactor : 0 ≤ (K : ℤ) * (2 * (q : ℤ) + 1) -
      (budgetPrefix rows d q).card := by
    apply sub_nonneg.mpr
    exact_mod_cast cap
  have hs := mul_nonneg hfactor (hn q)
  have ht := budgetPrefix_cost_with_slack rows d K price hm q hcap
  linarith only [hs, ht]

/-- Charging low rows with a common prefix budget also deducts the cost of
the high rows that use the same budget. -/
theorem low_cost_after_high {α : Type*} [DecidableEq α]
    (low high : Finset α) (d : α → ℕ) (sep : Disjoint low high)
    (K : ℕ) (price : ℕ → ℤ) (hn : ∀ b, 0 ≤ price b) (hm : Antitone price) (q : ℕ)
    (hcap : ∀ b ≤ q, (budgetPrefix (low ∪ high) d b).card ≤ K * (2*b + 1)) :
    (∑ v ∈ budgetPrefix low d q, price (d v)) ≤
      (K : ℤ) * price 0 + (2*K : ℤ) * (∑ b ∈ Finset.range q, price (b + 1)) -
      ∑ v ∈ budgetPrefix high d q, price (d v) := by
  classical
  have h := budgetPrefix_cost (low ∪ high) d K price hn hm q hcap
  have eq : budgetPrefix (low ∪ high) d q = budgetPrefix low d q ∪ budgetPrefix high d q := by
    ext v
    simp only [budgetPrefix, Finset.mem_filter, Finset.mem_union]
    tauto
  have hdis : Disjoint (budgetPrefix low d q) (budgetPrefix high d q) :=
    sep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [eq, Finset.sum_union (f := fun v => price (d v)) hdis] at h
  exact (le_sub_iff_add_le).mpr h

end Lean214

/- Source module: TransferPrefix. -/

namespace Lean214.Transfer
open Numeric
open scoped BigOperators Classical

theorem ordinary_price_antitone {p : Profile} {a c : Entry} {z : GainCert}
    (chk : ordinaryOK p a c z = true) : Antitone (lowFee p c) := by
  unfold ordinaryOK at chk
  simp only [Bool.and_eq_true] at chk
  apply antitone_nat_of_succ_le
  intro b
  by_cases h : b < c.quota
  · exact of_decide_eq_true (of_allN chk.1.2 h)
  · simp [lowFee, show ¬b+1 ≤ c.quota by omega]

theorem list_fin_sum {f : Nat → Nat} (n : Nat) :
    ((List.range n).map f).sum = ∑ b ∈ Finset.range n, f b := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

/-- The prefix capacities reserve one low price for every high head with d≤q.
Exactly that reservation is removed from each high-row net price. -/
theorem ordinary_low_budget {N : Nat} {A : Arena N} (x : Fin N → Bool → Nat)
    (p : Profile) (a c : Entry) (z : GainCert) (rc : Regular c.toRowSpec)
    (chk : ordinaryOK p a c z = true)
    (pack : ∀ (S : Finset (Fin N)) (b : Nat),
      (∀ v ∈ S, c.toRowSpec.guard ≤ max (x v false) (x v true)) →
      (∀ v ∈ S, failCount A c.toRowSpec x v ≤ b) → S.card ≤ 14*(2*b+1)) :
    let L := lowCandidates A x c.toRowSpec; let H := highCandidates A x c.toRowSpec
    let d := failCount A c.toRowSpec x
    (∑ v ∈ L, lowFee p c (d v)) + (∑ v ∈ H, lowFee p c (d v)) ≤ lowBase p c := by
  classical
  let L := lowCandidates A x c.toRowSpec
  let H := highCandidates A x c.toRowSpec
  let d := failCount A c.toRowSpec x
  change (∑ v ∈ L, lowFee p c (d v)) + (∑ v ∈ H, lowFee p c (d v)) ≤ lowBase p c
  have dis : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro v vl vh
    exact (Finset.mem_filter.mp vl).2.2 (Finset.mem_filter.mp vh).2
  have active : ∀ v ∈ L ∪ H, c.toRowSpec.guard ≤ max (x v false) (x v true) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · have own := (Finset.mem_filter.mp h).2.1
      exact (rc.above_guard _ own.1).trans own.2.2
    · have high := (Finset.mem_filter.mp h).2
      exact (le_min_iff.mp high.1).1.trans (le_max_left _ _)
  have cap : ∀ b ≤ c.quota, (budgetPrefix (L ∪ H) d b).card ≤ 14*(2*b+1) := by
    intro b _
    apply pack
    · exact fun v hv => active v (Finset.mem_filter.mp hv).1
    · exact fun _ hv => (Finset.mem_filter.mp hv).2
  have ant : Antitone (fun b => (lowFee p c b : Int)) := by
    intro b e h
    change (lowFee p c e : ℤ) ≤ (lowFee p c b : ℤ)
    exact_mod_cast (ordinary_price_antitone chk h)
  have bnd := budgetPrefix_cost (L ∪ H) d 14 (fun b => (lowFee p c b : Int))
    (by intro; positivity) ant c.quota cap
  have natBound : (∑ v ∈ budgetPrefix (L ∪ H) d c.quota, lowFee p c (d v)) ≤
      14 * lowFee p c 0 + 28 * ∑ b ∈ Finset.range c.quota, lowFee p c (b+1) := by
    apply Int.ofNat_le.mp
    push_cast
    norm_num at bnd ⊢
    simpa only [Nat.cast_sum] using bnd
  have eq : (∑ v ∈ budgetPrefix (L ∪ H) d c.quota, lowFee p c (d v)) =
      ∑ v ∈ L ∪ H, lowFee p c (d v) := by
    unfold budgetPrefix
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : d v ≤ c.quota <;> simp [h,lowFee]
  rw [eq,Finset.sum_union dis] at natBound
  unfold lowBase
  rw [list_fin_sum]
  omega

end Lean214.Transfer

/- Source module: Packing. -/

/-
The fixed-coordinate equivalence and the arc-cardinality argument below adapt
code copyright (c) 2026 OpenAI and Samuel Schlesinger, licensed under the
Apache License, Version 2.0. The source modules are FixedCoordinates.lean and
TournamentCounts.lean in CslibFrontier.Computability.QueryComplexity.
SensitivitySeparation.Internal, derived from OpenAI revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

/-! A first-moment packing bound on 401 groups and its directed-graph lift.
The fixed-coordinate equivalence and arc-counting calculation adapt the OpenAI /
cslib sensitivity-separation development (Apache 2.0). -/

set_option maxRecDepth 8192

namespace Lean214

open scoped BigOperators

section ArcCount
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def internalArcs (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => R p.1 p.2)

theorem card_arcs (S : Finset V)
    (hasym : ∀ ⦃v w⦄, R v w → ¬ R w v)
    (htotal : ∀ ⦃v w⦄, v ≠ w → R v w ∨ R w v) :
    (internalArcs R S).card = S.card.choose 2 := by
  classical
  let U := internalArcs R S
  let W := (S ×ˢ S).filter fun p => R p.2 p.1
  have hd : Disjoint U W := Finset.disjoint_left.mpr fun _ hp hq =>
    hasym (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hu : U.disjUnion W hd = S.offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_disjUnion, U, W, internalArcs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hi,hj⟩,h⟩ | ⟨⟨hi,hj⟩,h⟩)
      · exact ⟨hi,hj,fun he => by subst j; exact hasym h h⟩
      · exact ⟨hi,hj,fun he => by subst j; exact hasym h h⟩
    · exact fun ⟨hi,hj,hne⟩ => (htotal hne).imp (⟨⟨hi,hj⟩, ·⟩) (⟨⟨hi,hj⟩, ·⟩)
  have hs : U.card = W.card := Finset.card_equiv (Equiv.prodComm V V) fun p => by
    simp only [U, W, internalArcs, Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply]
    tauto
  have hc := congrArg Finset.card hu
  rw [Finset.card_disjUnion, ← hs, Finset.offDiag_card] at hc
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  change U.card = _
  omega

theorem sum_outdegree (S : Finset V) :
    ∑ v ∈ S, (S.filter (R v)).card = (internalArcs R S).card := by
  simp only [internalArcs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

end ArcCount

private noncomputable def fixedEquiv {α β : Type*} [DecidableEq α] (s : Finset α)
    (v : α → β) : {f : α → β // ∀ i ∈ s, f i = v i} ≃ ({i : α // i ∉ s} → β) where
  toFun f i := f.val i.val
  invFun f := ⟨fun i => if h : i ∈ s then v i else f ⟨i,h⟩, by
    intro i hi; simp [hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi, f.property i hi]
    · simp [hi]
  right_inv f := by funext i; simp [i.property]

private theorem card_fixed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (s : Finset α) (v : α → β) [DecidablePred (fun f : α → β => ∀ i ∈ s, f i = v i)] :
    (Finset.univ.filter fun f : α → β => ∀ i ∈ s, f i = v i).card =
      Fintype.card β ^ (Fintype.card α - s.card) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fixedEquiv s v),
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

abbrev Macro := Fin 401

/-- A color is independently chosen for each unordered pair. For every 15 groups
and every assignment of target socket identities, some edge disagrees at its head. -/
private theorem head_label_exists {X : Type*} [Fintype X] [DecidableEq X] (cardX : Fintype.card X = 401) (head : Finset X → X)
    (head_mem : ∀ e : Finset X, e.card = 2 → head e ∈ e) :
    ∃ L : Finset X → Bool, ∀ (S : Finset X) (c : X → Bool),
      (∀ e ∈ S.powersetCard 2, L e = c (head e)) → S.card ≤ 14 := by
  classical
  letI : DecidableEq (Finset X → Bool) := Classical.decEq _
  let I := (Finset.univ : Finset X).powersetCard 15
  let E := Fintype.card (Finset X)
  let allLabels : Finset (Finset X → Bool) := Finset.univ
  let event (s : Finset X) (c : s → Bool) :=
    allLabels.filter fun L : Finset X → Bool =>
      ∀ e ∈ s.powersetCard 2, L e = (if h : head e ∈ s then c ⟨head e,h⟩ else false)
  let bad := I.biUnion fun s => Finset.univ.biUnion (event s)
  have hcount (s : Finset X) (hs : s ∈ I) (c : s → Bool) :
      (event s c).card = 2 ^ (E-105) := by
    have h15 := (Finset.mem_powersetCard.mp hs).2
    change (Finset.univ.filter _).card = _
    rw [card_fixed]
    simp only [Fintype.card_bool, Finset.card_powersetCard, h15]
    rfl
  have hbad : bad.card ≤ (Nat.choose 401) 15 * 2^15 * 2^(E-105) := by
    calc
      bad.card ≤ ∑ s ∈ I, (Finset.univ.biUnion (event s)).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ I, ∑ _c : s → Bool, 2^(E-105) := by
        apply Finset.sum_le_sum; intro s hs
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => (hcount s hs c).le)
      _ = ∑ _s ∈ I, 2^15 * 2^(E-105) := by
        apply Finset.sum_congr rfl; intro s hs
        simp [Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [I, cardX, Nat.mul_assoc]
  have hbase : (Nat.choose 401) 15 * 2^15 < 2^105 := by
    have hb := Nat.descFactorial_le_pow 401 15
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hb
    have hfac : (Nat.factorial 15) = 1307674368000 := by decide
    rw [hfac] at hb
    norm_num1 at hb ⊢
    omega
  have hE : 105 ≤ E := by
    change 105 ≤ Fintype.card (Finset X)
    rw [Fintype.card_finset, cardX]; decide
  have htotal : bad.card < allLabels.card := by
    apply hbad.trans_lt
    calc
      (Nat.choose 401) 15 * 2^15 * 2^(E-105) < 2^105 * 2^(E-105) :=
        Nat.mul_lt_mul_of_pos_right hbase (by positivity)
      _ = 2^E := by rw [← pow_add]; exact congrArg (fun e : Nat => 2^e) (show 105+(E-105)=E by omega)
      _ = _ := by simp [allLabels, E]
  obtain ⟨L,hLuniv,hL⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨L,?_⟩
  intro S c hc
  by_contra! hlarge
  obtain ⟨s,hsub,h15⟩ := Finset.exists_subset_card_eq (show 15 ≤ S.card by omega)
  apply hL
  have hsI : s ∈ I := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h15⟩
  unfold bad
  rw [Finset.mem_biUnion]
  refine ⟨s, hsI, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨fun x : s => c x,Finset.mem_univ _,?_⟩
  unfold event
  rw [Finset.mem_filter]
  refine And.intro hLuniv ?_
  intro e he
  obtain ⟨hes,he2⟩ := Finset.mem_powersetCard.mp he
  have hh := hes (head_mem e he2)
  simpa [hh] using hc e (Finset.mem_powersetCard.mpr ⟨hes.trans hsub,he2⟩)


theorem macro_label_exists (head : Finset Macro → Macro)
    (head_mem : ∀ e : Finset Macro, e.card = 2 → head e ∈ e) :
    ∃ L : Finset Macro → Bool, ∀ (S : Finset Macro) (c : Macro → Bool),
      (∀ e ∈ S.powersetCard 2, L e = c (head e)) → S.card ≤ 14 :=
  head_label_exists (Fintype.card_fin 401) head head_mem

/-- A subset of at most b outgoing failures per vertex has a (2b+1)-fold
packing loss. The argument greedily takes a vertex with at most b incoming
failures on the current subset and discards its immediate neighborhood. -/
theorem directed_packing {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (K b : Nat) (S : Finset V)
    (out : ∀ v ∈ S, (S.filter (R v)).card ≤ b)
    (ind : ∀ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) → I.card ≤ K) :
    S.card ≤ K * (2*b+1) := by
  classical
  induction K generalizing S with
  | zero =>
    by_contra! h
    have hpos : 0 < S.card := by simpa using h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    have H := ind {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
    simp at H
  | succ K ih =>
    by_cases hn : S.Nonempty
    · have transposed :
          ∑ v ∈ S, (S.filter fun x => R x v).card = ∑ v ∈ S, (S.filter (R v)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      have hinc : ∃ v ∈ S, (S.filter fun x => R x v).card ≤ b := by
        by_contra! hh
        have hl := Finset.sum_lt_sum_of_nonempty hn hh
        have hu := Finset.sum_le_sum out
        omega
      obtain ⟨v,hv,hin⟩ := hinc
      let D := insert v (S.filter (R v) ∪ S.filter (fun u => R u v))
      let T := S \ D
      have hTS : T ⊆ S := Finset.sdiff_subset
      have quiet {x : V} (hx : x ∈ T) : x ≠ v ∧ ¬ R v x ∧ ¬ R x v := by
        have h := (Finset.mem_sdiff.mp hx).2
        have hxS := hTS hx
        simpa [D, hxS] using h
      have hnot : v ∉ T := fun hvT => (quiet hvT).1 rfl
      have hTI (I : Finset V) (hi : I ⊆ T) (indI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) :
          I.card ≤ K := by
        have hI : v ∉ I := fun hvI => hnot (hi hvI)
        have hcap := ind (insert v I) (Finset.insert_subset hv (hi.trans hTS)) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hxx|hxi <;> rcases Finset.mem_insert.mp hy with hyy|hyi
          · exact (hxy (hxx.trans hyy.symm)).elim
          · subst x; exact (quiet (hi hyi)).2.1
          · subst y; exact (quiet (hi hxi)).2.2
          · exact indI _ hxi _ hyi hxy)
        rw [Finset.card_insert_of_notMem hI] at hcap
        omega
      have ht := ih T (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans
        (out x (hTS hx))) hTI
      have hD : D.card ≤ 2*b+1 :=
        (Finset.card_insert_le _ _).trans (by
          have hU := Finset.card_union_le (S.filter (R v)) (S.filter fun x => R x v)
          have ho := out v hv
          omega)
      have htotal : S.card ≤ T.card+D.card := Finset.card_le_card_sdiff_add_card
      rw [Nat.succ_mul]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


abbrev Physical := Fin 6015
abbrev Fiber := Fin 15

/-- Half-circle tournament in the natural ordering of an odd-sized fiber. -/
def halfArc {n : Nat} (d : Nat) (x y : Fin n) : Prop :=
  (x.val < y.val ∧ y.val-x.val ≤ d) ∨ (y.val < x.val ∧ d < x.val-y.val)

instance {n d} (x y : Fin n) : Decidable (halfArc d x y) := by unfold halfArc; infer_instance

theorem halfArc_asymm {n d} {x y : Fin n} (h : halfArc d x y) : ¬halfArc d y x := by
  unfold halfArc at *; omega

theorem halfArc_total {n d} {x y : Fin n} (h : x ≠ y) : halfArc d x y ∨ halfArc d y x := by
  have hne : x.val ≠ y.val := fun hx => h (Fin.ext hx)
  unfold halfArc; omega

theorem halfArc_irrefl {n d} (x : Fin n) : ¬halfArc d x x := by simp [halfArc]

noncomputable def macroHead (e : Finset Macro) : Macro := by
  classical
  exact if h : ∃ z ∈ e, ∀ u ∈ e, u ≠ z → halfArc 200 u z then h.choose else 0

theorem macroHead_pair {x y : Macro} (h : halfArc 200 x y) : macroHead {x,y} = y := by
  classical
  have hx : x ≠ y := by rintro rfl; exact halfArc_irrefl _ h
  have H : ∃ z ∈ ({x,y} : Finset Macro), ∀ u ∈ ({x,y} : Finset Macro), u ≠ z → halfArc 200 u z := by
    refine ⟨y,by simp,?_⟩
    intro z hz hn; simp at hz; rcases hz with rfl|rfl
    · exact h
    · contradiction
  rw [macroHead, dif_pos H]
  rcases Finset.mem_insert.mp H.choose_spec.1 with he | he
  · have ht := H.choose_spec.2 y (by simp) (fun k => hx.symm (k.trans he))
    rw [he] at ht; exact (halfArc_asymm h ht).elim
  · exact Finset.mem_singleton.mp he

theorem macroHead_mem (e : Finset Macro) (he : e.card = 2) : macroHead e ∈ e := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp he
  rcases halfArc_total (d:=200) hxy with h|h
  · rw [macroHead_pair h]; simp
  · rw [Finset.pair_comm x y,macroHead_pair h]; simp

noncomputable def packingLabel : Finset Macro → Bool :=
  Classical.choose (macro_label_exists macroHead macroHead_mem)

theorem packingLabel_bound (S : Finset Macro) (c : Macro → Bool)
    (quiet : ∀ x ∈ S, ∀ y ∈ S, halfArc 200 x y → packingLabel {x,y} = c y) : S.card ≤ 14 := by
  apply (Classical.choose_spec (macro_label_exists macroHead macroHead_mem)) S c
  intro e he
  obtain ⟨hes,hecard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hecard
  have hx : x ∈ S := hes (by simp)
  have hy : y ∈ S := hes (by simp)
  rcases halfArc_total (d:=200) hxy with h|h
  · rw [macroHead_pair h]; exact quiet x hx y hy h
  · rw [Finset.pair_comm x y, macroHead_pair h]; exact quiet y hy x hx h

def rowEquiv : Macro × Fiber ≃ Physical := finProdFinEquiv
def rowMacro (v : Physical) : Macro := (rowEquiv.symm v).1
def rowFiber (v : Physical) : Fiber := (rowEquiv.symm v).2
def outerNeighbors (v : Physical) : Finset (Macro × Fiber) :=
  (Finset.univ.filter (halfArc 200 (rowMacro v))) ×ˢ Finset.univ
def innerNeighbors (v : Physical) : Finset (Macro × Fiber) :=
  {rowMacro v} ×ˢ (Finset.univ.filter (halfArc 7 (rowFiber v)))
noncomputable def arena401 : Arena 6015 where
  arrows v := (outerNeighbors v ∪ innerNeighbors v).map rowEquiv.toEmbedding
  selector v w := if rowMacro v = rowMacro w then none else some (packingLabel {rowMacro v,rowMacro w})
  loopless v := by
    intro h
    rcases Finset.mem_union.mp (Finset.mem_map_equiv.mp h) with ho|hi
    · exact halfArc_irrefl _ (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    · exact halfArc_irrefl _ (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).2

theorem arena401_arc (v w : Physical) : w ∈ arena401.arrows v ↔
    halfArc 200 (rowMacro v) (rowMacro w) ∨
      rowMacro w = rowMacro v ∧ halfArc 7 (rowFiber v) (rowFiber w) := by
  constructor
  · intro hm
    rcases Finset.mem_union.mp (Finset.mem_map_equiv.mp hm) with ho|hi
    · exact Or.inl (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    · obtain ⟨he,hf⟩ := Finset.mem_product.mp hi
      exact Or.inr ⟨Finset.mem_singleton.mp he,(Finset.mem_filter.mp hf).2⟩
  · intro h
    apply Finset.mem_map_equiv.mpr
    apply Finset.mem_union.mpr
    rcases h with ho|⟨he,hf⟩
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,Finset.mem_univ _⟩)
    · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩)

theorem arena401_asymm {v w : Physical} (h : w ∈ arena401.arrows v) : v ∉ arena401.arrows w := by
  rw [arena401_arc] at *
  rintro (hra | ⟨he,hr⟩) <;> rcases h with h | ⟨he',h'⟩
  · exact halfArc_asymm h hra
  · rw [he'] at hra; exact halfArc_irrefl _ hra
  · rw [he] at h; exact halfArc_irrefl _ h
  · exact halfArc_asymm h' hr

theorem arena401_total {v w : Physical} (h : v ≠ w) :
    w ∈ arena401.arrows v ∨ v ∈ arena401.arrows w := by
  rw [arena401_arc, arena401_arc]
  by_cases hm : rowMacro v = rowMacro w
  · have hf : rowFiber v ≠ rowFiber w := by
      intro he; apply h; apply rowEquiv.symm.injective; exact Prod.ext hm he
    rcases halfArc_total (d:=7) hf with h|h
    · exact Or.inl (Or.inr ⟨hm.symm,h⟩)
    · exact Or.inr (Or.inr ⟨hm,h⟩)
  · rcases halfArc_total (d:=200) hm with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem halfArc_card {d : Nat} (v : Fin (2*d+1)) :
    (Finset.univ.filter (halfArc d v)).card = d := by
  let f : Fin d → Fin (2*d+1) := fun t => ⟨(v.val+t.val+1) % (2*d+1), Nat.mod_lt _ (by omega)⟩
  have hval (x : Nat) (hx : x < 2*(2*d+1)) :
      x % (2*d+1) = (if x < 2*d+1 then x else x-(2*d+1)) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : 2*d+1 ≤ x), Nat.mod_eq_of_lt (by omega)]
  have hf (t : Fin d) : (f t).val =
      if v.val+t.val+1 < 2*d+1 then v.val+t.val+1 else v.val+t.val+1-(2*d+1) :=
    hval _ (by omega)
  have finj : Function.Injective f := by
    intro t u he
    have hv := congrArg Fin.val he
    rw [hf,hf] at hv
    split_ifs at hv <;> apply Fin.ext <;> omega
  have hr : (Finset.univ.filter (halfArc d v)) = Finset.univ.image f := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,exists_true_left]
    constructor
    · rintro (⟨hu,hb⟩|⟨hu,hb⟩)
      · refine ⟨⟨u.val-v.val-1,by omega⟩,?_⟩
        apply Fin.ext; rw [hf]; split_ifs <;> simp_all <;> omega
      · refine ⟨⟨2*d+u.val-v.val,by omega⟩,?_⟩
        apply Fin.ext; rw [hf]; split_ifs <;> simp_all <;> omega
    · rintro ⟨t,rfl⟩; unfold halfArc; rw [hf]; split_ifs <;> omega
  rw [hr, Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin]

theorem arena401_slots (v : Physical) :
    (arena401.arrows v).card + ((arena401.arrows v).filter fun w => arena401.selector v w = none).card ≤ 3014 := by
  classical
  have ho : (outerNeighbors v).card = 3000 := by
    simp [outerNeighbors, halfArc_card (d:=200), Fiber]
  have hi : (innerNeighbors v).card = 7 := by
    simp [innerNeighbors, halfArc_card (d:=7)]
  have hd : (arena401.arrows v).card ≤ 3007 := by
    change ((outerNeighbors v ∪ innerNeighbors v).map _).card ≤ 3007
    rw [Finset.card_map]; have H := Finset.card_union_le (outerNeighbors v) (innerNeighbors v); omega
  have hm : ((arena401.arrows v).filter fun w => arena401.selector v w = none) ⊆
      (innerNeighbors v).map rowEquiv.toEmbedding := by
    intro w hw
    obtain ⟨hmem,hsel⟩ := Finset.mem_filter.mp hw
    have hsame : rowMacro v = rowMacro w := by
      by_contra hn
      simp [arena401, hn] at hsel
    rw [arena401_arc] at hmem
    rcases hmem with h | ⟨_,h⟩
    · rw [hsame] at h; exact (halfArc_irrefl _ h).elim
    · exact Finset.mem_map_equiv.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr hsame.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have hb := Finset.card_le_card hm
  rw [Finset.card_map,hi] at hb
  omega


private theorem chosen_quiet {r : Bool → Nat} {g : Nat} (hi : g ≤ max (r false) (r true))
    {a : Bool} (ha : r a < g) : a = (if g ≤ r false then true else false) := by
  cases a <;> split_ifs <;> simp_all <;> omega

/-- Every active row on a low-failure prefix can contribute at most once to a
coherent class. The OR on internal arrows prevents two representatives in one
group; the one selected socket on a cross arrow fixes the quiet sign. -/
theorem arena401_pack (s : RowSpec) (r : Physical → Bool → Nat) (S : Finset Physical) (b : Nat)
    (active : ∀ x ∈ S, s.guard ≤ max (r x false) (r x true))
    (low : ∀ x ∈ S, failCount arena401 s r x ≤ b) :
    S.card ≤ 14 * (2*b+1) := by
  classical
  let R (v w : Physical) := w ∈ arena401.arrows v ∧ s.guard ≤ readGuard (arena401.selector v w) (r w)
  apply directed_packing R 14 b S
  · intro v hv
    apply (Finset.card_le_card ?_).trans (low v hv)
    intro w hw
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hw).2
  intro I hI nonconflict
  have hinj : Set.InjOn rowMacro (I : Set Physical) := by
    intro x hx y hy he
    by_contra hn
    rcases arena401_total hn with h|h
    · apply nonconflict x hx y hy hn
      exact ⟨h,by simpa [arena401,he,readGuard] using active y (hI hy)⟩
    · apply nonconflict y hy x hx (Ne.symm hn)
      exact ⟨h,by simpa [arena401,he,readGuard] using active x (hI hx)⟩
  let G := I.image rowMacro
  let rep (g : Macro) := if hg : g ∈ G then (Finset.mem_image.mp hg).choose else (0 : Physical)
  have rep_val {g : Macro} (hg : g ∈ G) : rep g ∈ I ∧ rowMacro (rep g) = g := by
    simp only [rep,dif_pos hg]; exact (Finset.mem_image.mp hg).choose_spec
  let c (g : Macro) := if s.guard ≤ r (rep g) false then true else false
  have bound := packingLabel_bound G c (by
    intro x hx y hy hxy
    have rx := rep_val hx
    have ry := rep_val hy
    have ne : x ≠ y := by rintro rfl; exact halfArc_irrefl _ hxy
    have rne : rep x ≠ rep y := by intro eq; exact ne (rx.2.symm.trans ((congrArg rowMacro eq).trans ry.2))
    have har : rep y ∈ arena401.arrows (rep x) :=
      (arena401_arc _ _).mpr (Or.inl (by simpa [rx.2,ry.2] using hxy))
    have no := nonconflict (rep x) rx.1 (rep y) ry.1 rne
    have hquiet : r (rep y) (packingLabel {x,y}) < s.guard := by
      by_contra! hf
      apply no
      refine ⟨har,?_⟩
      simpa [arena401,rx.2,ry.2,ne,readGuard] using hf
    exact chosen_quiet (active (rep y) (hI ry.1)) hquiet)
  simpa only [G, Finset.card_image_of_injOn hinj] using bound

end Lean214

/- Source module: TransferGeometry. -/

namespace Lean214.Transfer

open scoped BigOperators Classical

noncomputable abbrev hotRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :
    Finset (Fin N) := Finset.univ.filter (isHigh A c x)

noncomputable abbrev guardRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :
    Finset (Fin N) := Finset.univ.filter (isGuard A c x)

structure Tournament {N : Nat} (A : Arena N) : Prop where
  asymmetric : ∀ v w, w ∈ A.arrows v → v ∉ A.arrows w
  complete : ∀ v w, v ≠ w → w ∈ A.arrows v ∨ v ∈ A.arrows w

theorem guards_subset_hot {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    (rc : Regular c) : guardRows A c x ⊆ hotRows A c x :=
  fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high rc (Finset.mem_filter.mp hv).2⟩

theorem high_degrees_sum {N : Nat} {A : Arena N} (t : Tournament A) (H : Finset (Fin N)) :
    ∑ v ∈ H, (A.arrows v ∩ H).card = Numeric.tri H.card := by
  let R := fun (v w : Fin N) => w ∈ A.arrows v
  have e : ∀ v, H.filter (R v) = A.arrows v ∩ H := by
    intro v
    ext w
    simp [R,and_comm]
  calc
    _ = ∑ v ∈ H, (H.filter (R v)).card :=
      Finset.sum_congr rfl fun v _ => congrArg Finset.card (e v).symm
    _ = (internalArcs R H).card := sum_outdegree R H
    _ = _ := by
      rw [card_arcs R H (fun {_ _} h => t.asymmetric _ _ h) (fun {_ _} h => t.complete _ _ h)]
      exact Nat.choose_two_right H.card

theorem length_bound {n cap : Nat} (h : Numeric.tri n ≤ n*cap) : n ≤ 2*cap+1 := by
  by_contra! neg
  have a : 2*cap + 1 ≤ n-1 := by omega
  have mul := Nat.mul_le_mul_left n a
  have eq : n*(2*cap+1) = 2*(n*cap)+n := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  rw [eq] at mul
  unfold Numeric.tri at h
  omega

theorem all_lengths {N : Nat} {A : Arena N} (t : Tournament A) (S : Finset (Fin N))
    (L : Nat) (hs : ∀ v ∈ S, ((A.arrows v) ∩ S).card ≤ L) :
    S.card ≤ 2*L + 1 := by
  apply length_bound
  rw [← high_degrees_sum t S]
  calc
    _ ≤ ∑ _v ∈ S, L := Finset.sum_le_sum hs
    _ = S.card*L := by simp

theorem guard_count_bound {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {v : Fin N} (h : isGuard A c x v) : failCount A c x v ≤ c.quota+1 := by
  have l := h.1
  have u := h.2.1
  omega

theorem hot_non_guard_bound {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {v : Fin N} (h : isHigh A c x v) (ng : ¬isGuard A c x v) : failCount A c x v ≤ c.quota :=
  (h.2.resolve_right ng).1

theorem incoming_card_limit {N : Nat} {A : Arena N} (t : Tournament A)
    {G H : Finset (Fin N)} (incl : G ⊆ H) {v : Fin N} (hv : v ∈ H) :
    let o := ((A.arrows v) ∩ H).card
    let incoming := (G.filter fun w => v ∈ A.arrows w).card
    incoming ≤ G.card - (if v ∈ G then 1 else 0) ∧ incoming ≤ H.card-1-o := by
  dsimp only
  let I := G.filter fun w => v ∈ A.arrows w
  let O := A.arrows v ∩ H
  have noSelf : ∀ w ∈ I, w ≠ v := by
    intro w hw eq; subst w
    exact A.loopless _ (Finset.mem_filter.mp hw).2
  have ig : I ⊆ G.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨noSelf w hw,(Finset.mem_filter.mp hw).1⟩
  have oh : O ⊆ H.erase v := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨wo,wh⟩
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact A.loopless _ wo,wh⟩
  have io : I ⊆ (H.erase v) \ O := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨wg,wa⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨noSelf w hw,incl wg⟩,
      fun h => t.asymmetric _ _ wa (Finset.mem_inter.mp h).1⟩
  constructor
  · have b := Finset.card_le_card ig
    by_cases hg : v ∈ G
    · simpa [hg, Finset.card_erase_of_mem hg] using b
    · simpa [hg] using b
  · have b := Finset.card_le_card io
    rw [Finset.card_sdiff_of_subset oh,Finset.card_erase_of_mem hv] at b
    exact b

/-- The actual incoming rows may charge fewer sockets when multiple
guard sources select the same socket; the numeric certificate only needs this cap. -/
theorem hit_limit {N : Nat} {A : Arena N} (t : Tournament A) {G H : Finset (Fin N)}
    (incl : G ⊆ H) {v : Fin N} (hv : v ∈ H) (x : Fin N → Bool → Nat) :
    let active := (G.filter (fun w => v ∈ A.arrows w)).image (fun w => chosen (A.selector w v) (x v))
    active.card ≤ min 2 (min (G.card - (if v ∈ G then 1 else 0))
      (H.card-1-(A.arrows v ∩ H).card)) := by
  have size := charged_sockets_le A x G v
  obtain ⟨a,b⟩ := incoming_card_limit t incl hv
  obtain ⟨two,inc⟩ := le_min_iff.mp size
  exact le_min two (le_min (inc.trans a) (inc.trans b))

end Lean214.Transfer

/- Source module: TransferTokens. -/

namespace Lean214.Transfer

open Numeric
open scoped BigOperators Classical

/-- Removing the guard-repair sources leaves the high rows that can gain
through an own socket alone. -/
noncomputable abbrev pureRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :=
  hotRows A c x \ guardRows A c x

private theorem card_parts {α : Type} [DecidableEq α] {G H : Finset α} (sub : G ⊆ H) :
    G.card + (H \ G).card = H.card := by
  rw [Finset.card_sdiff_of_subset sub]
  have h := Finset.card_le_card sub
  omega

theorem arena_hit_cap {N : Nat} {A : Arena N} (ta : Tournament A)
    {c : RowSpec} (rc : Regular c) (x : Fin N → Bool → Nat)
    {v : Fin N} (hv : v ∈ hotRows A c x) :
    let H := hotRows A c x
    let G := guardRows A c x
    let cap := hitCap G.card (H \ G).card (A.arrows v ∩ H).card (decide (v ∈ G))
    (hitSockets A x c v).card ≤ cap ∧ cap < 3 := by
  dsimp only
  let H := hotRows A c x
  let G := guardRows A c x
  have sub : G ⊆ H := guards_subset_hot rc
  have eq := card_parts sub
  have b := hit_limit ta sub hv x
  change (hitSockets A x c v).card ≤ hitCap G.card (H \ G).card _ _ ∧ _
  constructor
  · unfold hitCap
    rw [eq]
    simp only [decide_eq_true_eq]
    exact b
  · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide : 2 < 3)

theorem arena_shape {N : Nat} {A : Arena N} (ta : Tournament A) {c : RowSpec}
    (rc : Regular c) (x : Fin N → Bool → Nat) :
    let G := guardRows A c x
    let P := pureRows A c x
    G.card < 2*c.quota+4 ∧ P.card < 2*c.quota+2 ∧
      feasibleShape c.quota G.card P.card = true := by
  let H := hotRows A c x
  let G := guardRows A c x
  let P := pureRows A c x
  let f := fun v => (A.arrows v ∩ H).card
  have sub : G ⊆ H := guards_subset_hot rc
  have eq := card_parts sub
  have hp : P ⊆ H := Finset.sdiff_subset
  have hl : ∀ v ∈ H, f v ≤ failCount A c x v :=
    fun v _ => internal_outdegree_le (fun _ h => (Finset.mem_filter.mp h).2) v
  have fg : ∀ v ∈ G, f v ≤ c.quota+1 :=
    fun v h => (hl v (sub h)).trans (guard_count_bound (Finset.mem_filter.mp h).2)
  have fp : ∀ v ∈ P, f v ≤ c.quota := by
    intro v h
    obtain ⟨hh,hg⟩ := Finset.mem_sdiff.mp h
    have ng : ¬isGuard A c x v := fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact (hl v hh).trans (hot_non_guard_bound (Finset.mem_filter.mp hh).2 ng)
  have psize : P.card ≤ 2*c.quota+1 := all_lengths ta P _ (by
    intro v h
    exact (Finset.card_le_card (Finset.inter_subset_inter_left hp)).trans (fp v h))
  have hsize : H.card ≤ 2*(c.quota+1)+1 := all_lengths ta H _ (by
    intro v h
    by_cases hg : v ∈ G
    · exact fg v hg
    · exact (fp v (Finset.mem_sdiff.mpr ⟨h,hg⟩)).trans (Nat.le_succ _))
  have gsize := Finset.card_le_card sub
  have ht : tri H.card ≤ G.card*(c.quota+1)+P.card*c.quota := by
    calc
      tri H.card = ∑ v ∈ H, f v := (high_degrees_sum ta H).symm
      _ = (∑ v ∈ P, f v) + ∑ v ∈ G, f v := (Finset.sum_sdiff sub).symm
      _ ≤ (∑ _v ∈ P, c.quota) + ∑ _v ∈ G, (c.quota+1) :=
        Nat.add_le_add (Finset.sum_le_sum fp) (Finset.sum_le_sum fg)
      _ = _ := by simp [Nat.add_comm]
  change G.card + P.card = H.card at eq
  change G.card < 2*c.quota+4 ∧ P.card < 2*c.quota+2 ∧ _
  refine ⟨by omega,by omega,?_⟩
  unfold feasibleShape
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  change G.card+P.card ≤ 2*c.quota+3 ∧ tri (G.card+P.card) ≤ _
  rw [eq]
  exact ⟨by omega,ht⟩

def arenaToken {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat)
    (H : Finset (Fin N)) (v : Fin N) : HeadToken :=
  ⟨(A.arrows v ∩ H).card, failCount A c x v⟩

theorem arenaToken_fits {N : Nat} {A : Arena N} {c : Entry} (rc : Regular c.toRowSpec)
    (x : Fin N → Bool → Nat) {z : GainCert} {v : Fin N}
    (hv : v ∈ hotRows A c.toRowSpec x) :
    let H := hotRows A c.toRowSpec x
    let G := guardRows A c.toRowSpec x
    let P := pureRows A c.toRowSpec x
    let b := decide (v ∈ G)
    let token := arenaToken A c.toRowSpec x H v
    0 ≤ z.charge c.quota b token.failures (hitCap G.card P.card token.degree b) →
    token.Fits c z G.card P.card b := by
  let H := hotRows A c.toRowSpec x
  let G := guardRows A c.toRowSpec x
  let P := pureRows A c.toRowSpec x
  let n := (A.arrows v ∩ H).card
  let d := failCount A c.toRowSpec x v
  dsimp only
  intro hz
  have hn : n ≤ d := internal_outdegree_le (fun _ h => (Finset.mem_filter.mp h).2) v
  have he : G.card + P.card = H.card := card_parts (guards_subset_hot rc)
  have hs : A.arrows v ∩ H ⊆ H.erase v := by
    intro w h
    obtain ⟨ha,hh⟩ := Finset.mem_inter.mp h
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact A.loopless _ ha,hh⟩
  have hnsize : n ≤ G.card + P.card - 1 := by
    rw [he, ← Finset.card_erase_of_mem hv]
    exact Finset.card_le_card hs
  by_cases hg : v ∈ G
  · have hd : d ≤ c.quota+1 := guard_count_bound (Finset.mem_filter.mp hg).2
    have HB : decide (v ∈ guardRows A c.toRowSpec x) = true := decide_eq_true hg
    exact ⟨hnsize, by rw [HB]; exact hn.trans hd,hn,hd,hz⟩
  · have ng : ¬isGuard A c.toRowSpec x v := fun h =>
      hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hd : d ≤ c.quota := hot_non_guard_bound (Finset.mem_filter.mp hv).2 ng
    have HB : decide (v ∈ guardRows A c.toRowSpec x) = false := decide_eq_false hg
    exact ⟨hnsize, by rw [HB]; exact hn.trans hd,hn,hd.trans (Nat.le_succ _),hz⟩

/-- The finite affine envelope applies to actual high heads. Its remaining
per-vertex premise is exactly the nonnegative charge certified by localHead. -/
theorem ordinary_arena_bound {N : Nat} {A : Arena N} (ta : Tournament A)
    (p : Profile) (a c : Entry) (z : GainCert) (x : Fin N → Bool → Nat)
    (rc : Regular c.toRowSpec) (chk : ordinaryOK p a c z = true) :
    let H := hotRows A c.toRowSpec x
    let G := guardRows A c.toRowSpec x
    let P := pureRows A c.toRowSpec x
    let tok := arenaToken A c.toRowSpec x H
    let ext := p.tail c.guard a.guard
    let cost := fun v b => (tok v).weighted p c ext z G.card P.card b
    (∀ v ∈ H, 0 ≤ z.charge c.quota (decide (v ∈ G)) (tok v).failures
        (hitCap G.card P.card (tok v).degree (decide (v ∈ G)))) →
    (lowBase p c : Int) + (∑ v ∈ G, (cost v true).surplus) +
        (∑ v ∈ P, (cost v false).surplus) ≤ (z.bound : Int) := by
  let H := hotRows A c.toRowSpec x
  let G := guardRows A c.toRowSpec x
  let P := pureRows A c.toRowSpec x
  let tok := arenaToken A c.toRowSpec x H
  let gs := G.toList.map tok
  let ps := P.toList.map tok
  dsimp only
  intro hpos
  have sub : G ⊆ H := guards_subset_hot rc
  have eq : G.card + P.card = H.card := card_parts sub
  have gLen : gs.length = G.card := by simp [gs]
  have pLen : ps.length = P.card := by simp [ps]
  obtain ⟨hm,hu,sh⟩ := arena_shape ta rc x
  have okG (v : Fin N) (hv : v ∈ G) : (tok v).Fits c z gs.length ps.length true := by
    rw [gLen,pLen]
    have h := arenaToken_fits rc x (sub hv) (hpos v (sub hv))
    have hb : decide (v ∈ guardRows A c.toRowSpec x) = true := decide_eq_true hv
    simpa only [hb] using h
  have okP (v : Fin N) (hv : v ∈ P) : (tok v).Fits c z gs.length ps.length false := by
    rw [gLen,pLen]
    obtain ⟨hh, hg⟩ := Finset.mem_sdiff.mp hv
    have h := arenaToken_fits rc x hh (hpos v hh)
    have hb : decide (v ∈ guardRows A c.toRowSpec x) = false := decide_eq_false hg
    simpa only [hb] using h
  have degreeSum : ((gs.map (fun t => (t.degree : Int))).sum +
      (ps.map (fun t => (t.degree : Int))).sum) = (tri (gs.length+ps.length) : Int) := by
    rw [gLen,pLen,eq]
    simp only [gs,ps,List.map_map,Finset.sum_map_toList,Function.comp_def]
    change (∑ v ∈ G, ((A.arrows v ∩ H).card : Int)) +
      (∑ v ∈ P, ((A.arrows v ∩ H).card : Int)) = (tri H.card : Int)
    rw [add_comm, Finset.sum_sdiff sub]
    rw [← Nat.cast_sum, high_degrees_sum ta H]
  have hg : ∀ w ∈ gs, w.Fits c z gs.length ps.length true := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact okG _ (Finset.mem_toList.mp hv)
  have hp : ∀ w ∈ ps, w.Fits c z gs.length ps.length false := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact okP _ (Finset.mem_toList.mp hv)
  have applied := ordinary_bound chk gs ps (gLen.symm ▸ hm) (pLen.symm ▸ hu)
    (by rw [gLen,pLen]; exact sh) hg hp degreeSum
  simpa only [gLen,pLen,gs,ps,totalSurplus,List.map_map,Finset.sum_map_toList,
    Function.comp_def] using applied

end Lean214.Transfer

/- Source module: TransferOrdinarySum. -/

namespace Lean214
open scoped BigOperators
open Numeric

/-- Convert the signed, per-unit high-head certificate into the scaled total
    count of sensitive flips. The low-row budget contains the contribution of
    every high head; its copy is canceled by the signed surplus at that head. -/
theorem ordinary_costs_bound {V : Type*} [DecidableEq V]
    (p : Profile) (a c : Entry) (z : GainCert) (L H G : Finset V)
    (o d : V → ℕ) (C nFlips : ℕ) (hG : G ⊆ H)
    (hc : ∀ v ∈ H, 0 ≤ z.charge c.quota (decide (v∈G)) (d v)
      (hitCap G.card (H\G).card (o v) (decide (v∈G))))
    (hlo : (∑ v ∈ L, lowFee p c (d v)) + (∑ v ∈ H, lowFee p c (d v)) ≤ lowBase p c)
    (hhi : (lowBase p c : ℤ) +
      (∑ v ∈ G, surplus p c (p.tail c.guard a.guard) z G.card (H\G).card (o v) (d v) true) +
      (∑ v ∈ H\G, surplus p c (p.tail c.guard a.guard) z G.card (H\G).card (o v) (d v) false) ≤
        (z.bound : ℤ))
    (hflips : nFlips ≤ (∑ v ∈ L, C * lowFee p c (d v)) +
      (∑ v ∈ H, C*(z.charge c.quota (decide (v∈G)) (d v)
        (hitCap G.card (H\G).card (o v) (decide (v∈G)))).toNat) +
      (∑ v ∈ G, C*((d v-o v) * p.tail c.guard a.guard))) :
    nFlips ≤ C*z.bound := by
  classical
  let P := H\G
  let low := fun v => lowFee p c (d v)
  let extra := fun v => (d v-o v) * p.tail c.guard a.guard
  let fee := fun v => (z.charge c.quota (decide (v∈G)) (d v)
      (hitCap G.card P.card (o v) (decide (v∈G)))).toNat
  have swG : ∀ v ∈ G, surplus p c (p.tail c.guard a.guard) z G.card P.card (o v) (d v) true =
      (fee v : ℤ) + (extra v : ℤ) - (low v : ℤ) := by
    intro v hv
    have nonneg := hc v (hG hv)
    simpa [surplus, fee, extra, low, P, hv] using congrArg
      (fun X : ℤ => X + ((d v-o v)*p.tail c.guard a.guard : ℕ) - (lowFee p c (d v) : ℤ))
      (Int.toNat_of_nonneg nonneg).symm
  have swP : ∀ v ∈ P, surplus p c (p.tail c.guard a.guard) z G.card P.card (o v) (d v) false =
      (fee v : ℤ) - (low v : ℤ) := by
    intro v hv
    obtain ⟨hH, hnot⟩ := Finset.mem_sdiff.mp hv
    have nonneg := hc v hH
    simpa [surplus, fee, low, P, hnot] using congrArg
      (fun X : ℤ => X - (lowFee p c (d v) : ℤ)) (Int.toNat_of_nonneg nonneg).symm
  change (lowBase p c : ℤ) + _ + (∑ v ∈ P, _) ≤ _ at hhi
  rw [Finset.sum_congr rfl swG, Finset.sum_congr rfl swP] at hhi
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hhi
  have feeSplit : (∑ v ∈ P, (fee v : ℤ)) + (∑ v ∈ G, (fee v : ℤ)) = ∑ v ∈ H, (fee v : ℤ) :=
    Finset.sum_sdiff hG
  have lowSplit : (∑ v ∈ P, (low v : ℤ)) + (∑ v ∈ G, (low v : ℤ)) = ∑ v ∈ H, (low v : ℤ) :=
    Finset.sum_sdiff hG
  have hLowInt : (∑ v ∈ L, (low v : ℤ)) + (∑ v ∈ H, (low v : ℤ)) ≤ (lowBase p c : ℤ) := by
    exact_mod_cast hlo
  have hunit : (∑ v ∈ L, (low v : ℤ)) + (∑ v ∈ H, (fee v : ℤ)) + (∑ v ∈ G, (extra v : ℤ)) ≤
      (z.bound : ℤ) := by linarith only [hLowInt, hhi, feeSplit, lowSplit]
  have hunitNat : (∑ v ∈ L, low v) + (∑ v ∈ H, fee v) + (∑ v ∈ G, extra v) ≤ z.bound := by
    exact_mod_cast hunit
  apply hflips.trans
  change (∑ v ∈ L, C*low v) + (∑ v ∈ H, C*fee v) + (∑ v ∈ G, C*extra v) ≤ _
  simpa only [Nat.mul_add, Finset.mul_sum] using Nat.mul_le_mul_left C hunitNat

end Lean214

/- Source module: TransferOrdinary. -/

namespace Lean214.Transfer

open Numeric
open scoped BigOperators Classical

/-- The complete nonuniform, small-quota sensitivity bound for the actual
401-by-15 stage. Each book-keeping entry is instantiated at the current
child inputs; the child profile may be scaled by any natural number. -/
theorem ordinary_full_count {I : Type} [Fintype I] [decI : DecidableEq I]
    (d C : Nat) (i j : Fin 22) (hij : i ≤ j) (z : GainCert)
    (rank : (I → Bool) → Nat) (input : Physical → Bool → I → Bool)
    (H : BoundsProfile 22 rank (fun l h => C*(pAt (d%4)).up l h)
      (fun l h => C*(pAt (d%4)).down l h))
    (height : ∀ w, rank w ≤ 22)
    (chk : ordinaryOK (pAt (d%4)) (entry (d%4) i.val) (entry (d%4) j.val) z = true)
    (start : gateRank arena401 (recipes214 d) (fun v b => rank (input v b)) < i.val+1) :
    (parentRises arena401 (recipes214 d) (postAt rank input) j).card ≤ C*z.bound := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let x := fun v b => rank (input v b)
  let Y := postAt rank input
  let p := pAt (d%4)
  let a := entry (d%4) i.val
  let c := entry (d%4) j.val
  let L := lowCandidates arena401 x c.toRowSpec
  let T := highCandidates arena401 x c.toRowSpec
  let G := guardCandidates arena401 x c.toRowSpec
  let f := failCount arena401 c.toRowSpec x
  let o := fun v => (arena401.arrows v ∩ T).card
  let hit := fun v => hitCap G.card (T\G).card (o v) (decide (v∈G))
  let amount := fun v => z.charge c.quota (decide (v∈G)) (f v) (hit v)
  have ta : Tournament arena401 :=
    ⟨fun _ _ h => arena401_asymm h,fun _ _ h => arena401_total h⟩
  have ra : Regular a.toRowSpec := recipes214_regular d i
  have rc : Regular c.toRowSpec := recipes214_regular d j
  have ord : OrderedEntries a.toRowSpec c.toRowSpec := recipes214_entries d i j hij
  change ordinaryOK p a c z = true at chk
  have checkCharge : chargeOK p a c z = true := by
    unfold ordinaryOK at chk
    simp only [Bool.and_eq_true] at chk
    exact chk.1.1
  have actual (v : Physical) (hv : v ∈ T) :
      0 ≤ amount v ∧
      ((∑ b : Bool, (ownLeaf arena401 x Y c.toRowSpec v b).card) +
       (∑ b ∈ hitSockets arena401 x c.toRowSpec v, (downLeaf x Y a.toRowSpec c.toRowSpec v b).card)) ≤
      C*(amount v).toNat := by
    have old : ¬rowWins arena401 a.toRowSpec x v := fun hw => start.not_ge
      (le_gateRank_of_wins arena401 (recipes214 d) x i ⟨v,hw⟩)
    have high : isHigh arena401 c.toRowSpec x v := (Finset.mem_filter.mp hv).2
    have hitBound : (hitSockets arena401 x c.toRowSpec v).card ≤ hit v := by
      exact (arena_hit_cap ta rc x hv).1
    have hsmall : hit v < 3 := (arena_hit_cap ta rc x hv).2
    have price := high_row_price input p C H height a c z v (hit v) ra ord checkCharge old high hitBound hsmall
    have flag : decide (v∈G) = decide (isGuard arena401 c.toRowSpec x v) := by
      simp only [G,guardCandidates,Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [amount,f,flag] using price
  have pos : ∀ v ∈ T, 0 ≤ amount v := fun v h => (actual v h).1
  have lo := ordinary_low_budget x p a c z rc chk (arena401_pack c.toRowSpec x)
  have high := ordinary_arena_bound ta p a c z x rc chk pos
  apply ordinary_costs_bound p a c z L T G o f C _ (guards_subset_hot rc) pos lo high
  have raw := gain_card arena401 (recipes214 d) x Y i j (post_one rank input)
    ra rc ord (recipes214_nested arena401 d) start
  apply raw.trans
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro v hv
      exact lowLeaf_price input p C H height c v rc hv
    · apply Finset.sum_le_sum
      intro v hv
      exact (actual v hv).2
  · apply Finset.sum_le_sum
    intro v _
    let out := externalHeads arena401 x c.toRowSpec v
    have count : out.card = f v - o v := by
      apply external_failure_count
      intro w hw
      exact (Finset.mem_filter.mp hw).2
    change (∑ w ∈ out, (downLeaf x Y a.toRowSpec c.toRowSpec w
        (chosen (arena401.selector v w) (x w))).card) ≤ C*((f v-o v)*p.tail c.guard a.guard)
    calc
      _ ≤ ∑ _w ∈ out, C * p.tail c.guard a.guard := Finset.sum_le_sum fun w _ =>
        downLeaf_tail input p C H height a c w _ ord
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,count]; ac_rfl

end Lean214.Transfer

/- Source module: TransferRiseCoordinates. -/

namespace Lean214.Transfer
open scoped Classical

/-- Product-coordinate enumeration preserves the entire rising event set. -/
theorem rising_eq_parentRises {N k d : Nat} (A : Arena N)
    (recipes : Nat → Fin k → RowSpec) (x : Coord N (d+1) → Bool) (j : Fin k) :
    (rising (rankAt A recipes (d+1)) x j.val).card =
      (parentRises A (recipes d) (postAt (rankAt A recipes d) (childInput x)) j).card := by
  classical
  let e := coordSuccEquiv (N:=N) (d:=d)
  have heq (p : Fin N) (b : Bool) (i : Coord N d) :
      rankAt A recipes (d+1) (@flip _ (Classical.decEq _) x {e.symm ((p,b),i)}) =
        gateRank A (recipes d) (postAt (rankAt A recipes d) (childInput x) (p,b) i) := by
    have f : @flip _ (Classical.decEq _) x {e.symm ((p,b),i)} = flip x {e.symm ((p,b),i)} :=
      congrArg (fun dec : DecidableEq (Coord N (d+1)) => @flip _ dec x {e.symm ((p,b),i)}) (Subsingleton.elim _ _)
    rw [f, rankAt_succ_eq]
    apply congrArg (gateRank A (recipes d))
    funext w t
    change childRanks A recipes (flip x {coordSuccEquiv.symm ((p,b),i)}) w t = _
    rw [childRanks_flip]
    simp only [postAt, Prod.mk.injEq,childRanks]
  have equal : (rising (rankAt A recipes (d+1)) x j.val).map e.toEmbedding =
      parentRises A (recipes d) (postAt (rankAt A recipes d) (childInput x)) j := by
    ext ⟨⟨p,b⟩,i⟩
    constructor
    · intro h
      obtain ⟨z,hz,ez⟩ := Finset.mem_map.mp h
      have hz' : j.val+1 ≤ rankAt A recipes (d+1) (@flip _ (Classical.decEq _) x {z}) :=
        (Finset.mem_filter.mp hz).2
      have eq : z = e.symm ((p,b),i) := e.apply_eq_iff_eq_symm_apply.mp ez
      rw [eq,heq] at hz'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz'⟩
    · intro h
      have hp := (Finset.mem_filter.mp h).2
      refine Finset.mem_map.mpr ⟨e.symm ((p,b),i),?_,e.apply_symm_apply _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(heq p b i).symm ▸ hp⟩
  rw [←equal,Finset.card_map]

end Lean214.Transfer

/- Source module: TransferOrdinaryLift. -/

namespace Lean214.Transfer

open Numeric

/-- The ordinary transfer counts individual Boolean coordinates after one recursive stage. -/
theorem ordinary_stage_rise (d C : Nat) (i j : Fin 22) (hij : i ≤ j) (z : GainCert)
    (chk : ordinaryOK (pAt (d%4)) (entry (d%4) i.val) (entry (d%4) j.val) z = true)
    (H : BoundsProfile 22 (rankAt arena401 recipes214 d)
      (fun l h => C*(pAt (d%4)).up l h) (fun l h => C*(pAt (d%4)).down l h))
    (input : Coord 6015 (d+1) → Bool)
    (start : rankAt arena401 recipes214 (d+1) input < i.val+1) :
    (rising (rankAt arena401 recipes214 (d+1)) input j.val).card ≤ C*z.bound := by
  rw [rising_eq_parentRises]
  exact ordinary_full_count d C i j hij z (rankAt arena401 recipes214 d)
    (childInput input) H (rankAt_le arena401 recipes214 d) chk start

end Lean214.Transfer

/- Source module: TransferUniform. -/

/-! Gains for entries with constant and equal target thresholds, the uniform
branch of the paired transfer. All thresholds below use physical scalar ranks,
so rank zero is inactive. -/

namespace Lean214.Transfer

/-- Both target sockets must exceed the same cutoff, for every allowed count. -/
def Uniform (s : RowSpec) (t : Nat) : Prop :=
  ∀ d, d ≤ s.quota → s.lower d = t ∧ s.upper d = t

theorem uniform_target_iff {s : RowSpec} {t d x y : Nat} (h : Uniform s t) :
    target s.quota s.lower s.upper d x y ↔ d ≤ s.quota ∧ t ≤ x ∧ t ≤ y := by
  constructor
  · rintro ⟨hd,hx,hy,_⟩
    exact ⟨hd, (h d hd).1 ▸ hx, (h d hd).1 ▸ hy⟩
  · rintro ⟨hd,hx,hy⟩
    exact ⟨hd, (h d hd).1.symm ▸ hx, (h d hd).1.symm ▸ hy,
      Or.inl ((h d hd).2.symm ▸ hx)⟩

theorem uniform_row_iff {N : Nat} {A : Arena N} {s : RowSpec} {t : Nat}
    (h : Uniform s t) (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A s x v ↔ failCount A s x v ≤ s.quota ∧
      t ≤ x v false ∧ t ≤ x v true :=
  (wins_iff_target A s x v).trans (uniform_target_iff h)

theorem readGuard_ge_of_both {x : Bool → Nat} {b : Nat} (s : Option Bool)
    (H : ∀ t, b ≤ x t) : b ≤ readGuard s x := by
  cases s with
  | none => exact (H false).trans (le_max_left _ _)
  | some t => exact H t

theorem chosen_eq_readGuard (s : Option Bool) (x : Bool → Nat) :
    x (chosen s x) = readGuard s x := by
  cases s with
  | some t => rfl
  | none =>
    by_cases h : x false < x true
    · simp [chosen, readGuard, h, max_eq_right h.le]
    · simp [chosen, readGuard, h, max_eq_left (Nat.le_of_not_gt h)]

/-- The unique possible own-target repair socket in the uniform case. -/
def lowSocket (x : Bool → Nat) : Bool := decide (x true < x false)

theorem lowSocket_eq {x : Bool → Nat} {t w : Nat} (hwt : w ≤ t) (b : Bool)
    (lo : x b < w) (hi : t ≤ x (!b)) : lowSocket x = b := by
  cases b <;> simp_all [lowSocket] <;> omega

def UniformOwn {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat)
    (w t : Nat) (v : Fin N) : Prop :=
  failCount A c x v ≤ c.quota ∧ ∃ b, x v b < w ∧ t ≤ x v (!b)

def UniformGuard {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat)
    (t : Nat) (v : Fin N) : Prop :=
  failCount A c x v = c.quota + 1 ∧ ∀ b, t ≤ x v b

def HighRow {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Prop :=
  ∀ b, g ≤ x v b

/-- Finite source conditions for an actual one-coordinate gain at a uniform
entry. The own-target case uses weak rejection to bound the old socket by w.
The guard case reads the old representative and has exactly q+1 failures. -/
theorem uniform_row_gain {N : Nat} {A : Arena N} {a c : RowSpec} {w t : Nat}
    (ha : Uniform a w) (hc : Uniform c t) (ord : OrderedEntries a c)
    (hwt : w ≤ t) {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (old : ¬rowWins A a x v)
    (new : rowWins A c y v) :
    (v = p ∧ UniformOwn A c x w t v ∧ lowSocket (x v) = b ∧
      x v b < w ∧ t ≤ y v b) ∨
    (v ≠ p ∧ UniformGuard A c x t v ∧ a.quota = c.quota ∧
      p ∈ A.arrows v ∧ chosen (A.selector v p) (x p) = b ∧
      a.guard ≤ x p b ∧ y p b < c.guard) := by
  have hnew := (uniform_row_iff hc y v).1 new
  have hold := (uniform_row_iff ha x v).not.1 old
  have hdw := failCount_mono A a c ord.cutoff x v
  by_cases vp : v = p
  · subst p
    have heq := own_failures_equal (A:=A) (s:=c) one
    have hd : failCount A c x v ≤ c.quota := heq ▸ hnew.1
    have hpost : ∀ e, t ≤ y v e := fun e => by cases e; exact hnew.2.1; exact hnew.2.2
    have hm : t ≤ x v (!b) := (one v (!b) (Or.inr (by cases b <;> decide))) ▸ hpost (!b)
    have hlt : x v b < w := by
      by_contra! hge
      apply hold
      refine ⟨hdw.trans (hd.trans ord.quota),?_⟩
      cases b
      · exact ⟨hge,hwt.trans hm⟩
      · exact ⟨hwt.trans hm,hge⟩
    exact Or.inl ⟨rfl,⟨hd,b,hlt,hm⟩,lowSocket_eq hwt b hlt hm,hlt,hpost b⟩
  · have ex : ∀ e, x v e = y v e := fun e => one v e (Or.inl vp)
    have targets : ∀ e, t ≤ x v e := by
      intro e; rw [ex]; cases e; exact hnew.2.1; exact hnew.2.2
    have hfail : a.quota < failCount A a x v := by
      by_contra! h
      exact hold ⟨h,hwt.trans (targets _),hwt.trans (targets _)⟩
    let X := fun z => readGuard (A.selector v z) (x z)
    let Y := fun z => readGuard (A.selector v z) (y z)
    have same : ∀ z ∈ A.arrows v, z ≠ p → X z = Y z := by
      intro z _ h
      have heq : x z = y z := funext (fun e => one z e (Or.inl h))
      simp [X,Y,heq]
    have newWeak := failCount_mono A a c ord.cutoff y v
    have dropW : failures (A.arrows v) a.guard Y < failures (A.arrows v) a.guard X :=
      (newWeak.trans (hnew.1.trans ord.quota)).trans_lt hfail
    have dropS : failures (A.arrows v) c.guard Y < failures (A.arrows v) c.guard X :=
      hnew.1.trans_lt (ord.quota.trans_lt (hfail.trans_le hdw))
    obtain ⟨mem,oldW,_,_⟩ := failures_drop same dropW
    obtain ⟨_,oldS,newS,eq⟩ := failures_drop same dropS
    have fz := chosen_of_drop (sel:=A.selector v p)
      (fun e he => one p e (Or.inr he)) oldS newS
    obtain ⟨so,sn⟩ := readGuard_drop (sel:=A.selector v p) ord.cutoff
      (fun e he => one p e (Or.inr he)) oldW newS
    have feq : failCount A c x v = failCount A c y v + 1 := eq
    have hN := hnew.1
    have hQ := ord.quota
    exact Or.inr ⟨vp,⟨by omega,targets⟩,by omega,mem,fz,so,sn⟩


theorem uniform_family_price {Z α : Type*} [DecidableEq Z] (F : Finset α) (cost : α → Finset Z) (B : Nat)
      (bound : ∀ a ∈ F, (cost a).card ≤ B) : (F.biUnion cost).card ≤ F.card * B := by
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum bound).trans_eq (by simp))

/-- Every possible repair coordinate is counted in the union of four families.
L and U index low and high own-target repairs. E is the set of selected failed
arrows into heads outside G. I is the set of distinct sockets hit inside G. -/
theorem uniform_union_price {Z V : Type*} [DecidableEq Z] [DecidableEq V]
    (hits : Finset Z) (L U : Finset V) (E : Finset (V × V)) (I : Finset (V × Bool))
    (own : V → Finset Z) (ext : V × V → Finset Z) (ins : V × Bool → Finset Z)
    (low high outside inside : Nat)
    (hl : ∀ v ∈ L, (own v).card ≤ low)
    (hu : ∀ v ∈ U, (own v).card ≤ high)
    (he : ∀ e ∈ E, (ext e).card ≤ outside)
    (hi : ∀ s ∈ I, (ins s).card ≤ inside)
    (cover : hits ⊆ (L.biUnion own ∪ U.biUnion own) ∪ (E.biUnion ext ∪ I.biUnion ins)) :
    hits.card ≤ L.card*low + U.card*high + E.card*outside + I.card*inside := by
  classical
  have a := Finset.card_le_card cover
  have b := Finset.card_union_le (L.biUnion own ∪ U.biUnion own) (E.biUnion ext ∪ I.biUnion ins)
  have d := Finset.card_union_le (L.biUnion own) (U.biUnion own)
  have e := Finset.card_union_le (E.biUnion ext) (I.biUnion ins)
  have fl := uniform_family_price L own low hl
  have fu := uniform_family_price U own high hu
  have fe := uniform_family_price E ext outside he
  have fi := uniform_family_price I ins inside hi
  omega

/-- Failed guard incidences emanating from a given source set. -/
noncomputable def failedEdges {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (G : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (G ×ˢ Finset.univ).filter fun e =>
    e.2 ∈ A.arrows e.1 ∧ s.guard ≤ readGuard (A.selector e.1 e.2) (x e.2)

theorem mem_failedEdges {N : Nat} {A : Arena N} {s : RowSpec}
    {x : Fin N → Bool → Nat} {G : Finset (Fin N)} {v p : Fin N} :
    (v,p) ∈ failedEdges A s x G ↔ v ∈ G ∧ p ∈ A.arrows v ∧
      s.guard ≤ readGuard (A.selector v p) (x p) := by
  simp [failedEdges]

theorem card_failedEdges {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (G : Finset (Fin N)) :
    (failedEdges A s x G).card = ∑ v ∈ G, failCount A s x v := by
  unfold failedEdges failCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  have eq : (Finset.univ.filter (fun p => p ∈ A.arrows v ∧
      s.guard ≤ readGuard (A.selector v p) (x p))) =
      (A.arrows v).filter (fun p => s.guard ≤ readGuard (A.selector v p) (x p)) := by
    ext p; simp
  rw [eq, Finset.sum_filter]

/-- Deterministic socket read by each guard arrow at the starting input. -/
def hitSocket {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (e : Fin N × Fin N) :
    Fin N × Bool := (e.2, chosen (A.selector e.1 e.2) (x e.2))

/-- Distinct inside sockets are bounded both by the number of incoming
incidences and by the two physical sockets of each inside head. -/
theorem uniform_inside_card {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat)
    (G : Finset (Fin N)) (edges : Finset (Fin N × Fin N)) :
    ((edges.filter (fun e => e.2 ∈ G)).image (hitSocket A x)).card ≤
      min (edges.filter (fun e => e.2 ∈ G)).card (2 * G.card) := by
  apply le_min Finset.card_image_le
  have hsub : (edges.filter (fun e => e.2 ∈ G)).image (hitSocket A x) ⊆
      G ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h).2,Finset.mem_univ _⟩
  simpa [Nat.mul_comm] using Finset.card_le_card hsub

/-- Split outgoing guard-source incidences into their internal tournament
and everything else. The result gives both guard coefficients in the verifier. -/
theorem uniform_guard_coefficients {N : Nat} (A : Arena N) (c : RowSpec)
    (x : Fin N → Bool → Nat) (t : Nat) (G : Finset (Fin N))
    (src : ∀ v ∈ G, UniformGuard A c x t v)
    (internal : ((failedEdges A c x G).filter fun e => e.2 ∈ G).card = G.card.choose 2) :
    let E := failedEdges A c x G
    (E.filter (fun e => e.2 ∉ G)).card = (c.quota+1)*G.card - G.card.choose 2 ∧
    ((E.filter (fun e => e.2 ∈ G)).image (hitSocket A x)).card ≤
      min (G.card.choose 2) (2*G.card) := by
  dsimp only
  have hall : (failedEdges A c x G).card = (c.quota + 1)*G.card := by
    rw [card_failedEdges, Finset.sum_congr rfl (fun v hv => (src v hv).1)]
    simp [Nat.mul_comm]
  have hsum := Finset.card_filter_add_card_filter_not (s := failedEdges A c x G)
    (fun e => e.2 ∈ G)
  have hIn := uniform_inside_card A x G (failedEdges A c x G)
  rw [internal] at hIn
  exact ⟨by omega,hIn⟩


noncomputable def uniformOwnRows {N : Nat} (A : Arena N) (c : RowSpec)
    (x : Fin N → Bool → Nat) (w t : Nat) : Finset (Fin N) := by
  classical exact Finset.univ.filter (UniformOwn A c x w t)

noncomputable def uniformGuardRows {N : Nat} (A : Arena N) (c : RowSpec)
    (x : Fin N → Bool → Nat) (t : Nat) : Finset (Fin N) := by
  classical exact Finset.univ.filter (UniformGuard A c x t)

noncomputable def uniformHighOwnRows {N : Nat} (A : Arena N) (c : RowSpec)
    (x : Fin N → Bool → Nat) (w t : Nat) : Finset (Fin N) := by
  classical exact (uniformOwnRows A c x w t).filter (HighRow x c.guard)

theorem uniformOwn_low {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {w t : Nat} (hwt : w ≤ t) (hgt : c.guard ≤ t) {v : Fin N}
    (hv : UniformOwn A c x w t v) :
    x v (lowSocket (x v)) < w ∧ (¬ HighRow x c.guard v → x v (lowSocket (x v)) < c.guard) := by
  obtain ⟨_,b,lo,hi⟩ := hv
  rw [lowSocket_eq hwt b lo hi]
  refine ⟨lo,?_⟩
  intro notHigh
  by_contra! h
  apply notHigh
  intro e
  by_cases hb : e = b
  · simpa [hb] using h
  · have eq : e = !b := by cases e <;> cases b <;> simp_all
    simpa [eq] using hgt.trans hi

/-- Uniform raw gain on arbitrary coordinates. A and D bound, respectively,
the child ranks that rise to the target and fall below the strong guard.
The hypotheses on these four local prices apply to each physical socket.
The only counting inputs are packing of the own rows, and the internal
arc count of the guard-source tournament. -/
theorem uniform_gain_count {N : Nat} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A : Arena N) (a c : RowSpec) (w t : Nat) (ha : Uniform a w) (hc : Uniform c t)
    (ord : OrderedEntries a c) (hwt : w ≤ t) (hgt : c.guard ≤ t)
    (x : Fin N → Bool → Nat) (dest : Z → Fin N → Bool → Nat)
    (loc : Z → Fin N × Bool) (single : ∀ z, SingleSocket x (dest z) (loc z).1 (loc z).2)
    (reject : ∀ v, ¬ rowWins A a x v) (hits : Finset Z)
    (arrive : ∀ z ∈ hits, ∃ v, rowWins A c (dest z) v)
    (ownP guardP : Fin N × Bool → Finset Z)
    (ownCover : ∀ z ∈ hits, t ≤ dest z (loc z).1 (loc z).2 → z ∈ ownP (loc z))
    (guardCover : ∀ z ∈ hits, dest z (loc z).1 (loc z).2 < c.guard → z ∈ guardP (loc z))
    (low high outside inside K : Nat)
    (lp : ∀ s : Fin N × Bool, x s.1 s.2 < c.guard → (ownP s).card ≤ low)
    (hp : ∀ s : Fin N × Bool, x s.1 s.2 < w → (ownP s).card ≤ high)
    (op : ∀ s : Fin N × Bool, a.guard ≤ x s.1 s.2 → (guardP s).card ≤ outside)
    (ip : ∀ s : Fin N × Bool, t ≤ x s.1 s.2 → (guardP s).card ≤ inside)
    (packing : (uniformOwnRows A c x w t).card ≤ K*(2*c.quota+1))
    (tourney : let G := uniformGuardRows A c x t
      ((failedEdges A c x G).filter fun e => e.2 ∈ G).card = G.card.choose 2) :
    let m := (uniformGuardRows A c x t).card
    let u := (uniformHighOwnRows A c x w t).card
    hits.card ≤ u*high + (K*(2*c.quota+1)-u)*low +
      ((c.quota+1)*m - m.choose 2)*outside + min (m.choose 2) (2*m)*inside := by
  classical
  let O := uniformOwnRows A c x w t
  let U := uniformHighOwnRows A c x w t
  let L := O \ U
  let G := uniformGuardRows A c x t
  let all := failedEdges A c x G
  let E := all.filter fun e => e.2 ∉ G
  let I := (all.filter fun e => e.2 ∈ G).image (hitSocket A x)
  let own := fun v => ownP (v,lowSocket (x v))
  let ext := fun e => if a.guard ≤ x (hitSocket A x e).1 (hitSocket A x e).2
      then guardP (hitSocket A x e) else ∅
  have gu : ∀ v ∈ G, UniformGuard A c x t v := fun v h => (Finset.mem_filter.mp h).2
  have ou : ∀ v ∈ O, UniformOwn A c x w t v := fun v h => (Finset.mem_filter.mp h).2
  have usub : U ⊆ O := Finset.filter_subset _ _
  have lcard : L.card ≤ K*(2*c.quota+1) - U.card := by
    rw [Finset.card_sdiff_of_subset usub]
    exact Nat.sub_le_sub_right packing _
  have lowP : ∀ v ∈ L, (own v).card ≤ low := by
    intro v hv
    obtain ⟨vo,nu⟩ := Finset.mem_sdiff.mp hv
    exact lp _ ((uniformOwn_low hwt hgt (ou v vo)).2 fun high => nu (Finset.mem_filter.mpr ⟨vo,high⟩))
  have highP : ∀ v ∈ U, (own v).card ≤ high := by
    intro v hv
    exact hp _ (uniformOwn_low hwt hgt (ou v (usub hv))).1
  have extP : ∀ e ∈ E, (ext e).card ≤ outside := by
    intro e _
    dsimp only [ext]
    split_ifs with he
    · exact op _ he
    · simp
  have intP : ∀ s ∈ I, (guardP s).card ≤ inside := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    exact ip _ ((gu e.2 (Finset.mem_filter.mp he).2).2 _)
  have cov : hits ⊆ (L.biUnion own ∪ U.biUnion own) ∪ (E.biUnion ext ∪ I.biUnion guardP) := by
    intro z hz
    obtain ⟨v,hv⟩ := arrive z hz
    obtain ⟨vp,vo,socket,_,rise⟩ | ⟨_,vg,_,mem,socket,high0,fall⟩ :=
      uniform_row_gain ha hc ord hwt (single z) (reject v) hv
    · have lv : v ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,vo⟩
      have sock : (v, lowSocket (x v)) = loc z := Prod.ext vp socket
      have ownz : z ∈ own v := by
        change z ∈ ownP (v,lowSocket (x v))
        rw [sock]
        exact ownCover z hz (vp ▸ rise)
      apply Finset.mem_union_left
      by_cases vU : v ∈ U
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,vU,ownz⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨lv,vU⟩,ownz⟩)
    · have gv : v ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,vg⟩
      let e := (v,(loc z).1)
      have sock : hitSocket A x e = loc z := Prod.ext rfl socket
      have old : c.guard ≤ readGuard (A.selector v (loc z).1) (x (loc z).1) := by
        rw [← chosen_eq_readGuard, socket]
        exact ord.cutoff.trans high0
      have inAll : e ∈ all := mem_failedEdges.mpr ⟨gv,mem,old⟩
      have dec := guardCover z hz fall
      apply Finset.mem_union_right
      by_cases inG : (loc z).1 ∈ G
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨loc z,?_,dec⟩
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨inAll,inG⟩,sock⟩
      · apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨inAll,inG⟩,?_⟩
        simpa only [ext,sock,if_pos high0] using dec
  obtain ⟨ec,ic⟩ := uniform_guard_coefficients A c x t G gu tourney
  have priced := uniform_union_price hits L U E I own ext guardP low high outside inside
    lowP highP extP intP cov
  change hits.card ≤ U.card*high + (K*(2*c.quota+1)-U.card)*low +
    ((c.quota+1)*G.card-G.card.choose 2)*outside + min (G.card.choose 2) (2*G.card)*inside
  have ce : E.card = (c.quota+1)*G.card-G.card.choose 2 := ec
  have ci : I.card ≤ min (G.card.choose 2) (2*G.card) := ic
  rw [ce] at priced
  have il := Nat.mul_le_mul_right low lcard
  have ii := Nat.mul_le_mul_right inside ci
  omega

end Lean214.Transfer

/- Source module: TransferUniformGeometry. -/

namespace Lean214.Transfer
open scoped BigOperators Classical

theorem uniform_geometry {N : Nat} {A : Arena N} (tourn : Tournament A)
    (a c : RowSpec) (w t : Nat) (ua : Uniform a w) (ord : OrderedEntries a c)
    (wt : w ≤ t) (gt : c.guard ≤ t) (x : Fin N → Bool → Nat)
    (reject : ∀ v, ¬rowWins A a x v) :
    let G := uniformGuardRows A c x t
    let U := uniformHighOwnRows A c x w t
    G.card < 2*c.quota+4 ∧ U.card < 2*c.quota+2 ∧
    (0 < G.card → a.quota = c.quota) ∧ (0 < U.card → c.guard < w) ∧
    Numeric.tri (G.card+U.card) ≤ G.card*(c.quota+1)+U.card*c.quota ∧
    ((failedEdges A c x G).filter fun e => e.2 ∈ G).card = G.card.choose 2 := by
  classical
  let G := uniformGuardRows A c x t
  let U := uniformHighOwnRows A c x w t
  let H := G ∪ U
  have hg : ∀ v ∈ G, UniformGuard A c x t v := fun v h => (Finset.mem_filter.mp h).2
  have hu : ∀ v ∈ U, UniformOwn A c x w t v ∧ HighRow x c.guard v := by
    intro v h; exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,(Finset.mem_filter.mp h).2⟩
  have disj : Disjoint G U := by
    apply Finset.disjoint_left.mpr; intro v vg vu
    have e := (hg _ vg).1; have z := (hu _ vu).1.1; omega
  have ac : ∀ v ∈ H, ∀ b, c.guard ≤ x v b := by
    intro v hv b; rcases Finset.mem_union.mp hv with g|u
    · exact gt.trans ((hg _ g).2 b)
    · exact (hu _ u).2 b
  have cap (S : Finset (Fin N)) (hs : S ⊆ H) (v : Fin N) :
      (A.arrows v ∩ S).card ≤ failCount A c x v := by
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨mem,inp⟩
    exact Finset.mem_filter.mpr ⟨mem,readGuard_ge_of_both _ (ac _ (hs inp))⟩
  have gl := all_lengths tourn G (c.quota+1) (fun v hv =>
    (cap G Finset.subset_union_left v).trans (hg _ hv).1.le)
  have ul := all_lengths tourn U c.quota (fun v hv =>
    (cap U Finset.subset_union_right v).trans (hu _ hv).1.1)
  have quota (h : 0 < G.card) : a.quota = c.quota := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp h
    have fail := (hg v hv).1
    have count := failCount_mono A a c ord.cutoff x v
    have old := (uniform_row_iff ua x v).not.1 (reject v)
    have bad : ¬failCount A a x v ≤ a.quota := fun q =>
      old ⟨q,wt.trans ((hg v hv).2 _),wt.trans ((hg v hv).2 _)⟩
    have qord := ord.quota
    omega
  have cutoff (h : 0 < U.card) : c.guard < w := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp h
    obtain ⟨b,low,_⟩ := (hu v hv).1.2
    exact ((hu v hv).2 b).trans_lt low
  have degg : (∑ v ∈ G, (A.arrows v ∩ H).card) ≤ G.card*(c.quota+1) := by
    exact (Finset.sum_le_sum fun v hv => (cap H (fun _ h => h) v).trans (hg v hv).1.le).trans_eq (by simp)
  have degu : (∑ v ∈ U, (A.arrows v ∩ H).card) ≤ U.card*c.quota := by
    exact (Finset.sum_le_sum fun v hv => (cap H (fun _ h => h) v).trans (hu v hv).1.1).trans_eq (by simp)
  have split : (∑ v ∈ H, (A.arrows v ∩ H).card) =
      (∑ v ∈ G, (A.arrows v ∩ H).card) + ∑ v ∈ U, (A.arrows v ∩ H).card := Finset.sum_union disj
  have hc : H.card = G.card + U.card := Finset.card_union_of_disjoint disj
  have arcs : ((failedEdges A c x G).filter fun e => e.2 ∈ G) =
      internalArcs (fun (v p : Fin N) => p ∈ A.arrows v) G := by
    ext ⟨v,p⟩; simp only [Finset.mem_filter,mem_failedEdges,internalArcs,Finset.mem_product]
    constructor
    · rintro ⟨⟨vg,mem,_⟩,pg⟩; exact ⟨⟨vg,pg⟩,mem⟩
    · rintro ⟨⟨vg,pg⟩,mem⟩; exact ⟨⟨vg,mem,readGuard_ge_of_both _ (fun b => gt.trans ((hg _ pg).2 b))⟩,pg⟩
  refine ⟨by change G.card < _; omega,by change U.card < _; omega,quota,cutoff,?_,?_⟩
  · change Numeric.tri (G.card+U.card) ≤ _
    rw [←hc,← high_degrees_sum tourn H,split]
    exact Nat.add_le_add degg degu
  · rw [arcs]
    exact card_arcs _ G (by intro v p h; exact tourn.asymmetric v p h)
      (by intro v p h; exact tourn.complete v p h)

theorem uniform_own_pack (c : RowSpec) (w t : Nat) (x : Physical → Bool → Nat)
    (gt : c.guard ≤ t) :
    (uniformOwnRows arena401 c x w t).card ≤ 14*(2*c.quota+1) := by
  apply arena401_pack c x
  · intro v hv
    obtain ⟨_,b,_,hi⟩ := (Finset.mem_filter.mp hv).2
    exact (gt.trans hi).trans (by cases b <;> simp)
  · exact fun v hv => (Finset.mem_filter.mp hv).2.1

end Lean214.Transfer

/- Source module: TransferUniformCoord. -/

namespace Lean214.Transfer
open scoped Classical

theorem tree_flip_at_loc {N k d : Nat} (A : Arena N) (R : Nat → Fin k → RowSpec)
    (input : Coord N (d+1) → Bool) (z : Coord N (d+1)) (w : Fin N) (s : Bool) :
    let e := coordSuccEquiv (N:=N) (d:=d)
    let pack := e z
    childRanks A R (flip input {z}) w s =
      if (w,s) = pack.1 then rankAt A R d (flip (childInput input w s) {pack.2})
      else childRanks A R input w s := by
  let e := coordSuccEquiv (N:=N) (d:=d)
  rcases h : e z with ⟨⟨v,b⟩,q⟩
  have e0 : z = e.symm ((v,b),q) := by rw [←h,e.symm_apply_apply]
  change childRanks A R (flip input {z}) w s = if (w,s) = (e z).1 then _ else _
  rw [h]
  conv_lhs => rw [e0]
  rw [childRanks_flip]
  simp only [Prod.mk.injEq]

theorem tree_flip_is_single {N k d : Nat} (A : Arena N) (R : Nat → Fin k → RowSpec)
    (input : Coord N (d+1) → Bool) (z : Coord N (d+1)) :
    SingleSocket (childRanks A R input) (childRanks A R (flip input {z}))
      (coordSuccEquiv z).1.1 (coordSuccEquiv z).1.2 := by
  intro w s h
  have hn : (w,s) ≠ (coordSuccEquiv z).1 := by
    intro eq; exact h.elim (fun hv => hv (congrArg Prod.fst eq)) (fun hb => hb (congrArg Prod.snd eq))
  simp only [tree_flip_at_loc, if_neg hn]


theorem rising_mem_rank {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (input : I → Bool)
    (j : Nat) (z : I) [dI : DecidableEq I] : z ∈ rising rank input j ↔ j+1 ≤ rank (flip input {z}) := by
  have eqf : @flip _ (Classical.decEq _) input {z} = @flip _ dI input {z} :=
    congrArg (fun de : DecidableEq I => @flip _ de input {z}) (Subsingleton.elim _ _)
  simp only [rising,Finset.mem_filter,Finset.mem_univ,true_and,eqf]
theorem falling_mem_rank {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (input : I → Bool)
    (j : Nat) (z : I) [dI : DecidableEq I] : z ∈ falling rank input j ↔ rank (flip input {z}) < j+1 := by
  have eqf : @flip _ (Classical.decEq _) input {z} = @flip _ dI input {z} :=
    congrArg (fun de : DecidableEq I => @flip _ de input {z}) (Subsingleton.elim _ _)
  simp only [falling,Finset.mem_filter,Finset.mem_univ,true_and,eqf]
theorem tree_rising_wins {N k d : Nat} (A : Arena N) (R : Nat → Fin k → RowSpec)
    (nested : LevelsNested A (R d)) (input : Coord N (d+1) → Bool)
    (j : Fin k) (z : Coord N (d+1)) (hz : z ∈ rising (rankAt A R (d+1)) input j) :
    ∃ v, rowWins A (R d j) (childRanks A R (flip input {z})) v := by
  have hr : j.val+1 ≤ rankAt A R (d+1) (@flip _ (Classical.decEq _) input {z}) :=
    (Finset.mem_filter.mp hz).2
  have eqf : @flip _ (Classical.decEq _) input {z} = flip input {z} :=
    congrArg (fun de : DecidableEq (Coord N (d+1)) => @flip _ de input {z}) (Subsingleton.elim _ _)
  rw [eqf, rankAt_succ_eq] at hr
  exact (levelWins_iff_le_gateRank A (R d) nested (childRanks A R (flip input {z})) j).2 hr

end Lean214.Transfer

/- Source module: TransferUniformLift. -/

namespace Lean214.Transfer

open Lean214.Numeric
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

private theorem uniform_of_checked {p : Profile} {a c : Entry} {bound : Nat}
    (chk : uniformOK p a c bound = true) :
    Uniform a.toRowSpec (a.lo 0+1) ∧ Uniform c.toRowSpec (c.lo 0+1) := by
  unfold uniformOK at chk
  simp only [Bool.and_eq_true] at chk
  have aux (e : Entry) (check : allN (e.quota+1)
      (fun d => e.lo d == e.lo 0 && e.hi d == e.lo 0) = true) :
      Uniform e.toRowSpec (e.lo 0+1) := by
    intro d hd
    have h := of_allN check (show d < e.quota+1 from Nat.lt_succ_of_le hd)
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨congrArg Nat.succ h.1,congrArg Nat.succ h.2⟩
  exact ⟨aux a chk.1.1,aux c chk.1.2⟩

private theorem raw_tail_le (p : Profile) {i t r : Nat} (htr : t ≤ r) (hr : r < 22) :
    p.down i r ≤ p.tail i t := by
  unfold Profile.tail
  have b := le_maxN (fun s => p.down i (t+s)) (show r-t < 22-t by omega)
  simpa only [Nat.add_sub_of_le htr, Nat.add_sub_cancel_left,
    show t + (r-t) = r by omega] using b

/-- Every uniform row case selected by the numerical certificate bounds the
actual rank increases of the concrete Boolean tower. -/
theorem uniform_stage_rise_of_packing {N : Nat} (A : Arena N) (tour : Tournament A)
    (pack : ∀ (c : RowSpec) w t (r : Fin N → Bool → Nat), c.guard ≤ t →
      (uniformOwnRows A c r w t).card ≤ 14*(2*c.quota+1)) (d C : Nat) (i j : Fin 22) (hij : i ≤ j)
    (p : Profile) (bound : Nat)
    (chk : uniformOK p (entry (d%4) i) (entry (d%4) j) bound = true)
    (H : BoundsProfile 22 (rankAt A recipes214 d)
      (fun s t => C*p.up s t) (fun s t => C*p.down s t))
    (input : Coord N (d+1) → Bool)
    (start : rankAt A recipes214 (d+1) input < i.val+1) :
    (rising (rankAt A recipes214 (d+1)) input j).card ≤ C*bound := by
  classical
  let a := entry (d%4) i; let c := entry (d%4) j
  let curr := childRanks A recipes214 input
  let events := rising (rankAt A recipes214 (d+1)) input j
  let e := coordSuccEquiv (N:=N) (d:=d)
  let loc := fun z => (e z).1
  let dest := fun z => childRanks A recipes214 (flip input {z})
  let rank := rankAt A recipes214 d
  let embed (s : Fin N × Bool) : Coord N d ↪ Coord N (d+1) :=
    ⟨fun v => e.symm (s,v),fun _ _ h => congrArg Prod.snd (e.symm.injective h)⟩
  let own := fun s : Fin N × Bool => (rising rank (childInput input s.1 s.2) (c.lo 0)).map (embed s)
  let guard := fun s : Fin N × Bool => (falling rank (childInput input s.1 s.2) c.guard).map (embed s)
  obtain ⟨wa,tc⟩ := @uniform_of_checked p a c bound chk
  have ord := recipes214_entries d i j hij
  have wt : a.lo 0 ≤ c.lo 0 := Nat.le_of_succ_le_succ (ord.lower 0 (Nat.zero_le _))
  have gt : c.guard ≤ c.lo 0 := Nat.le_of_succ_le_succ ((recipes214_regular d j).above_guard 0 (Nat.zero_le _))
  have gwt : c.guard ≤ a.lo 0 := Nat.le_of_succ_le_succ
    (ord.cutoff.trans ((recipes214_regular d i).above_guard 0 (Nat.zero_le _)))
  have tt : c.lo 0 < 22 := (recipes214_valid d j).lower_zero_le
  have reject (v : Fin N) : ¬rowWins A a.toRowSpec curr v :=
    fun vwin => start.not_ge (le_gateRank_of_wins _ (recipes214 d) _ i ⟨v,vwin⟩)
  have arrive (z : Coord N (d+1)) (hz : z ∈ events) : ∃ v, rowWins A c.toRowSpec (dest z) v :=
    tree_rising_wins A recipes214 (recipes214_nested A d) input j z hz
  have one (z : Coord N (d+1)) : SingleSocket curr (dest z) (loc z).1 (loc z).2 :=
    tree_flip_is_single A recipes214 input z
  have atLoc (z : Coord N (d+1)) :
      dest z (loc z).1 (loc z).2 = rank (flip (childInput input (loc z).1 (loc z).2) {(e z).2}) := by
    exact (tree_flip_at_loc A recipes214 input z (loc z).1 (loc z).2).trans
      (if_pos (Prod.eta (loc z)))
  have oc (z : Coord N (d+1)) (_ : z ∈ events)
      (h : c.lo 0+1 ≤ dest z (loc z).1 (loc z).2) : z ∈ own (loc z) := by
    rw [atLoc] at h
    exact Finset.mem_map.mpr ⟨(e z).2,(rising_mem_rank rank (childInput input (loc z).1 (loc z).2) (c.lo 0) (e z).2).2 h,e.symm_apply_apply z⟩
  have gc (z : Coord N (d+1)) (_ : z ∈ events)
      (h : dest z (loc z).1 (loc z).2 < c.guard+1) : z ∈ guard (loc z) := by
    rw [atLoc] at h
    exact Finset.mem_map.mpr ⟨(e z).2,(falling_mem_rank rank (childInput input (loc z).1 (loc z).2) c.guard (e z).2).2 h,e.symm_apply_apply z⟩
  have up (s : Fin N × Bool) (l : Nat) (hlt : l ≤ c.lo 0) (h : curr s.1 s.2 < l+1) :
      (own s).card ≤ C*p.up l (c.lo 0) := by
    rw [show (own s).card = (rising rank (childInput input s.1 s.2) (c.lo 0)).card from Finset.card_map _]
    exact H.1 _ _ _ hlt tt h
  have down (s : Fin N × Bool) (l : Nat) (hgl : c.guard ≤ l) (h : l+1 ≤ curr s.1 s.2) :
      (guard s).card ≤ C*p.tail c.guard l := by
    rw [show (guard s).card = (falling rank (childInput input s.1 s.2) c.guard).card from Finset.card_map _]
    exact H.down_of_envelope _ le_rfl hgl h (rankAt_le A recipes214 d _) (fun r h1 h2 =>
      Nat.mul_le_mul_left C (raw_tail_le p h1 h2))
  let G := uniformGuardRows A c.toRowSpec curr (c.lo 0+1)
  let U := uniformHighOwnRows A c.toRowSpec curr (a.lo 0+1) (c.lo 0+1)
  obtain ⟨hm,hu,hq,hg,deg,arc⟩ := uniform_geometry tour a.toRowSpec c.toRowSpec (a.lo 0+1) (c.lo 0+1) wa ord
    (Nat.succ_le_succ wt) (Nat.succ_le_succ gt) curr reject
  have total := uniform_gain_count A a.toRowSpec c.toRowSpec (a.lo 0+1) (c.lo 0+1) wa tc ord
    (Nat.succ_le_succ wt) (Nat.succ_le_succ gt) curr dest loc one reject events arrive own guard
    oc gc _ _ _ _ 14 (fun s => up s _ gt) (fun s => up s _ wt)
    (fun s => down s _ (Nat.le_of_succ_le_succ ord.cutoff)) (fun s => down s _ gt)
    (pack _ _ _ curr (Nat.succ_le_succ gt)) arc
  have nu := @uniformOK_bound p a c bound G.card U.card chk hm hu hq (fun h => Nat.ne_of_lt (Nat.lt_of_succ_lt_succ (hg h))) deg
  have nominal : U.card * (if c.guard < a.lo 0 then p.up (a.lo 0) (c.lo 0) else 0) =
      U.card * p.up (a.lo 0) (c.lo 0) := by
    by_cases h : c.guard < a.lo 0
    · simp [h]
    · have empty : U.card = 0 := Nat.eq_zero_of_not_pos (fun v => h (Nat.lt_of_succ_lt_succ (hg v)))
      simp [empty]
  apply le_trans _ (Nat.mul_le_mul_left C nu)
  change events.card ≤ C*uniformValue p a c G.card U.card
  simp only [uniformValue]
  rw [nominal]
  simpa only [G,U,Nat.choose_two_right,tri,Entry.toRowSpec,Nat.mul_add,Nat.mul_left_comm C] using total

/-- Specialization to the concrete clustered tournament on 6,015 rows. -/
theorem uniform_stage_rise (d C : Nat) (i j : Fin 22) (hij : i ≤ j)
    (p : Profile) (bound : Nat)
    (chk : uniformOK p (entry (d%4) i) (entry (d%4) j) bound = true)
    (H : BoundsProfile 22 (rankAt arena401 recipes214 d)
      (fun s t => C*p.up s t) (fun s t => C*p.down s t))
    (input : Coord 6015 (d+1) → Bool)
    (start : rankAt arena401 recipes214 (d+1) input < i.val+1) :
    (rising (rankAt arena401 recipes214 (d+1)) input j).card ≤ C*bound :=
  uniform_stage_rise_of_packing arena401
    ⟨fun _ _ h => arena401_asymm h, fun _ _ h => arena401_total h⟩
    uniform_own_pack d C i j hij p bound chk H input start

end Lean214.Transfer

/- Source module: Final. -/

namespace Lean214

open Numeric Transfer
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Every gain or loss case selected for the four phases bounds actual single-bit
flips in the recursive Boolean function. -/
theorem rawStageBounds214 : RawStageBounds arena401 recipes214 := by
  constructor
  · intro d C code z mem hij hj before x start
    let t := d % 4
    let i : Fin 22 := ⟨code/22, hij.trans_lt hj⟩
    let j : Fin 22 := ⟨code%22, hj⟩
    let a := entry t i
    let c := entry t j
    have checked := gainChecked (Nat.mod_lt d (by decide : 0 < 4)) mem
    change (if c.quota ≥ 4 then uniformOK (pAt t) a c z.bound
      else ordinaryOK (pAt t) a c z) = true at checked
    by_cases large : c.quota ≥ 4
    · rw [if_pos large] at checked
      exact uniform_stage_rise d C i j hij (pAt t) z.bound checked before x start
    · rw [if_neg large] at checked
      exact ordinary_stage_rise d C i j hij z checked before x start
  · intro d C code bound mem hij hj next before x high shell
    have checked := lossChecked (Nat.mod_lt d (by decide : 0 < 4)) mem
    apply loss_stage_checked arena401 _ d C code bound checked hij hj next before x high shell
    intro v
    rw [guardSockets_card]
    exact arena401_slots v

end Lean214

theorem solution : SensitivityCampaign.AchievesExponent (2.14001 : ℝ) :=
  Lean214.achieve_of_rawStageBounds Lean214.rawStageBounds214
