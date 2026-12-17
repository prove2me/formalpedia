-- Prove2me | solution 1 for OrientedLatticeShift.three_lower
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T06:33:01.190485+00:00
-- url     : https://prove2.me/submissions/c28a87f7-216d-4045-8f30-33c8680c9775

import Theorems.hex_06.hex_a7.Thm_OrientedLatticeShift_plane_lower
import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

/-- The integer sup metric. -/
def δ (g h : Lattice d) : ℕ := Finset.univ.sup fun i => (g i - h i).natAbs

theorem δ_le {g h : Lattice d} {r : ℕ} :
    δ g h ≤ r ↔ ∀ i, (g i - h i).natAbs ≤ r := by
  simp [δ, Finset.sup_le_iff]

@[simp] theorem δ_self (g : Lattice d) : δ g g = 0 := by simp [δ]
theorem δ_comm (g h : Lattice d) : δ g h = δ h g := by
  unfold δ
  congr 1
  funext i
  omega

theorem δ_triangle (g h k : Lattice d) : δ g k ≤ δ g h + δ h k := by
  apply δ_le.mpr
  intro i
  have e := δ_le.mp (le_refl (δ g h)) i
  have f := δ_le.mp (le_refl (δ h k)) i
  omega

@[simp] theorem δ_add (g h k : Lattice d) : δ (g + k) (h + k) = δ g h := by
  simp [δ]

@[simp] theorem δ_sub (g h : Lattice d) : δ (g - h) 0 = δ g h := by
  simp [δ]

@[simp] theorem δ_zero_sub (g h : Lattice d) : δ 0 (g - h) = δ g h := by
  rw [δ_comm,δ_sub]

abbrev Ball (d r : ℕ) := {g : Lattice d // δ g 0 ≤ r}

instance ballFinite (r : ℕ) : Finite (Ball d r) := by
  let f : Ball d r → Fin d → Fin (2*r+1) := fun v i =>
    ⟨(v.val i + r).toNat, by
      have hi := δ_le.mp v.property i
      rw [Pi.zero_apply] at hi
      omega⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  funext i
  have hg := δ_le.mp g.property i
  have hh := δ_le.mp h.property i
  have e : (g.val i + r).toNat = (h.val i + r).toNat := congrArg Fin.val (congrFun he i)
  rw [Pi.zero_apply] at hg hh
  omega

theorem δ_neg (g : Lattice d) : δ (-g) 0 = δ g 0 := by simp [δ]

theorem δ_plus (g h : Lattice d) : δ (g+h) 0 ≤ δ g 0 + δ h 0 := by
  have e := δ_triangle (g+h) h 0
  rw [show δ (g+h) h = δ g 0 by simpa using δ_add g 0 h] at e
  exact e

end Grid
end OrientedLatticeShift

open Set OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Coding

variable {d r : ℕ}

abbrev Raw (d : ℕ) := Lattice d → Lattice d → Fin 16

def view (g : Lattice d) (w : Raw d) : Raw d := fun s p => w s (p+g)

theorem view_add (g h : Lattice d) (w : Raw d) :
    view g (view h w) = view (g+h) w := by
  funext s p
  simp [view,add_assoc]

@[simp] theorem view_zero (w : Raw d) : view 0 w = w := by
  funext s p
  simp [view]

def Proper (r : ℕ) (w : Raw d) : Prop :=
  ∀ s : Lattice d, s ≠ 0 → δ s 0 ≤ r → ∀ p : Lattice d, w s p ≠ w s (p+s)

theorem Proper.mono {w : Raw d} (hw : Proper r w) {b : ℕ} (hb : b ≤ r) :
    Proper b w := fun _ h e => hw _ h (e.trans hb)

theorem Proper.at_view {w : Raw d} (hw : Proper r w) (g : Lattice d) :
    Proper r (view g w) := by
  intro s hs h p
  simp only [view, add_right_comm p s g]
  exact hw s hs h _

def Same (b : ℕ) (w z : Raw d) : Prop :=
  ∀ s p, δ p 0 ≤ b → w s p = z s p

theorem Same.mono {w z : Raw d} (e : Same r w z) {b : ℕ} (hb : b ≤ r) :
    Same b w z := fun _ _ h => e _ _ (h.trans hb)

theorem Same.at_view {w z : Raw d} {g : Lattice d} {b : ℕ}
    (e : Same r w z) (h : b + δ g 0 ≤ r) : Same b (view g w) (view g z) := by
  intro s p hp
  apply e
  have := δ_plus p g
  omega

def Local {α : Sort*} (f : Raw d → α) : Prop :=
  ∃ b : ℕ, ∀ w z, Same b w z → f w = f z

theorem Local.const {α : Sort*} (a : α) : Local (fun _ : Raw d => a) :=
  ⟨0,fun _ _ _ => rfl⟩

theorem Local.map {α β : Sort*} {f : Raw d → α} (h : Local f) (p : α → β) :
    Local (fun w => p (f w)) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun w z e => congrArg p (hb w z e)⟩

theorem Local.pair {α β γ : Sort*} {f : Raw d → α} {g : Raw d → β}
    (h : Local f) (k : Local g) (p : α → β → γ) :
    Local (fun w => p (f w) (g w)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, fun w z e => by dsimp only; rw [ha w z (e.mono (by omega)),hb w z (e.mono (by omega))]⟩

theorem Local.at_view {α : Sort*} {f : Raw d → α} (h : Local f) (g : Lattice d) :
    Local (fun w => f (view g w)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a+δ g 0,fun w z e => ha _ _ (e.at_view (le_refl _))⟩

def Sees (r : ℕ) (A : Raw d → Prop) (w : Raw d) : Prop :=
  ∃ g, δ g 0 ≤ r ∧ A (view g w)

theorem Local.sees {A : Raw d → Prop} (h : Local A) (r : ℕ) : Local (Sees r A) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+r,?_⟩
  intro w z e
  apply propext
  constructor <;> rintro ⟨g,hg,h⟩
  · exact ⟨g,hg,(ha _ _ (e.at_view (g := g) (by omega))) ▸ h⟩
  · exact ⟨g,hg,(ha _ _ (e.at_view (g := g) (by omega))).symm ▸ h⟩

def Separated (r : ℕ) (A : Raw d → Prop) : Prop :=
  ∀ w, Proper r w → A w → ∀ g, δ g 0 ≤ r → A (view g w) → g = 0

def label (r : ℕ) (w : Raw d) (g : Ball d r) : Fin 16 := w g.val 0

theorem label_local (d r : ℕ) : Local (@label d r) :=
  ⟨0,fun w z h => funext fun g => h _ _ (by simp)⟩

theorem label_sep (i : Ball d r → Fin 16) :
    Separated r (fun w => label r w = i) := by
  intro w hw h g hg h'
  by_contra he
  have e := congrFun (Eq.trans h (Eq.symm h')) (⟨g,hg⟩ : Ball d r)
  exact hw g he hg 0 e

/-- A finite greedy construction relative to an arbitrary local predicate. -/
theorem local_net (r : ℕ) {U : Raw d → Prop} (hu : Local U) :
    ∃ A : Raw d → Prop, Local A ∧ (∀ w, A w → U w) ∧ Separated r A ∧
      ∀ w, Proper r w → U w → Sees r A w := by
  classical
  let _ := Fintype.ofFinite (Ball d r)
  suffices ∀ s : Finset (Ball d r → Fin 16),
      ∃ A : Raw d → Prop, Local A ∧ (∀ w, A w → U w) ∧ Separated r A ∧
        ∀ w, Proper r w → U w → label r w ∈ s → Sees r A w by
    obtain ⟨A,ha,hb,hc,he⟩ := this Finset.univ
    exact ⟨A,ha,hb,hc,fun w hw h => he w hw h (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => False, Local.const _, fun _ h => h.elim,fun _ _ h => h.elim,
      fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨A,ha,hb,hc,he⟩ := ih
    let B (w : Raw d) := A w ∨ ((U w ∧ label r w = i) ∧ ¬Sees r A w)
    have hl : Local B :=
      ha.pair ((hu.pair (label_local d r) (fun p a => p ∧ a = i)).pair
        (ha.sees r) (fun p q => p ∧ ¬q)) Or
    refine ⟨B,hl,?_,?_,?_⟩
    · rintro w (h|⟨⟨h,_⟩,_⟩)
      · exact hb w h
      · exact h
    · intro w hw x g hg y
      rcases x with x|⟨⟨_,x⟩,ex⟩ <;> rcases y with y|⟨⟨_,y⟩,ey⟩
      · exact hc _ hw x _ hg y
      · exact (ey ⟨-g,by rw [δ_neg]; exact hg,by rw [view_add,neg_add_cancel,view_zero]; exact x⟩).elim
      · exact (ex ⟨g,hg,y⟩).elim
      · exact label_sep i w hw x g hg y
    · intro w hw h hmem
      by_cases e : Sees r A w
      · obtain ⟨g,hg,hh⟩ := e
        exact ⟨g,hg,Or.inl hh⟩
      · have eq : label r w = i := (Finset.mem_insert.mp hmem).resolve_right
          fun t => e (he w hw h t)
        exact ⟨0,by simp,by rw [view_zero]; exact Or.inr ⟨⟨h,eq⟩,e⟩⟩

/-- A local binary code with a syndetic set of unassigned sites. -/
structure Plan (d : ℕ) where
  guard : ℕ
  reach : ℕ
  bit : Raw d → Fin 2
  hole : Raw d → Prop
  bLocal : Local bit
  hLocal : Local hole
  reserve : ∀ w, Proper guard w → Sees reach hole w

def Plan.blank (d : ℕ) : Plan d where
  guard := 0
  reach := 0
  bit := fun _ => 0
  hole := fun _ => True
  bLocal := Local.const _
  hLocal := Local.const _
  reserve := fun _ _ => ⟨0,by simp,trivial⟩

def Plan.Fits (P : Plan d) (w : Raw d) (x : Config d) : Prop :=
  ∀ g, ¬P.hole (view g w) → x g = P.bit (view g w)

def Breaks (s : Lattice d) (b : ℕ) : Set (Config d) :=
  {x | ∃ g : Lattice d, δ g 0 ≤ b ∧ x g ≠ x (g+s)}

theorem clopen_breaks (s : Lattice d) (b : ℕ) : IsClopen (Breaks s b) := by
  rw [show Breaks s b = ⋃ g : Ball d b, {x : Config d | x g.val ≠ x (g.val+s)} by
    ext; simp [Breaks,Ball]]
  apply isClopen_iUnion_of_finite
  intro g
  exact (isClopen_discrete {a : Fin 2 × Fin 2 | a.1 ≠ a.2}).preimage
    (f := fun x : Config d => (x g.val, x (g.val+s)))
    ((continuous_apply g.val).prodMk (continuous_apply (g.val+s)))

def flip (a : Fin 2) : Fin 2 := a+1

theorem flip_ne : ∀ a : Fin 2, flip a ≠ a := by decide

theorem remote (hd : 0 < d) (n : ℕ) : ∃ t : Lattice d, δ t 0 = n := by
  let t : Lattice d := fun _ => n
  refine ⟨t,le_antisymm (δ_le.mpr (by intro i; simp [t])) ?_⟩
  simpa [t] using δ_le.mp (le_refl (δ t 0)) ⟨0,hd⟩

/-- Choose a sparse set A in the holes. At a site of A, force a difference
from its s-neighbor and protect both sites. Near a distant translate of each
marker at least one old hole survives. -/
theorem protect (hd : 0 < d) (P : Plan d) {s : Lattice d} (hs : s ≠ 0) :
    ∃ (Q : Plan d) (b : ℕ), ∀ w x, Proper Q.guard w → Q.Fits w x →
      Proper P.guard w ∧ P.Fits w x ∧ x ∈ Breaks s b := by
  classical
  obtain ⟨t,ht⟩ := remote hd (P.reach + δ s 0 + 1)
  let r := P.reach + δ t 0 + δ s 0
  let b := r + P.reach
  have rs : δ s 0 ≤ r := by unfold r; omega
  obtain ⟨A,ha,hu,hsep,hc⟩ := local_net r P.hLocal
  let U (w : Raw d) := P.hole w ∧ ¬A w ∧ ¬A (view (-s) w)
  let f (w : Raw d) := if A w then flip (P.bit (view s w)) else P.bit w
  have hf : Local f := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := P.bLocal
    refine ⟨i+j+δ s 0,?_⟩
    intro w z he
    unfold f
    simp only [hi w z (he.mono (by omega)),hj w z (he.mono (by omega)),
      hj (view s w) (view s z) (he.at_view (by omega))]
  have hl : Local U := P.hLocal.pair (ha.pair (ha.at_view (-s))
    (fun p q => ¬p ∧ ¬q)) And
  have hits (w : Raw d) (hw : Proper (P.guard+r) w) : Sees b A w := by
    obtain ⟨g,hg,h⟩ := P.reserve w (hw.mono (by omega))
    obtain ⟨v,hv,h'⟩ := hc _ ((hw.mono (show r ≤ P.guard+r by omega)).at_view g) h
    rw [view_add] at h'
    exact ⟨v+g,(δ_plus _ _).trans (Nat.add_le_add hv hg),h'⟩
  have kept (w : Raw d) (hw : Proper (P.guard+r) w) : Sees (b+r) U w := by
    obtain ⟨g,hg,h⟩ := hits w hw
    let z := view g w
    have hz : Proper (P.guard+r) z := hw.at_view _
    obtain ⟨v,hv,h'⟩ := P.reserve (view t z) ((hz.mono (by omega)).at_view _)
    rw [view_add] at h'
    have low : δ s 0 < δ (v+t) 0 := by
      have hh := δ_triangle t (v+t) 0
      rw [show δ t (v+t) = δ v 0 by rw [δ_comm]; simpa using δ_add v 0 t] at hh
      omega
    have high : δ (v+t) 0 + δ s 0 ≤ r := by
      have := δ_plus v t
      unfold r
      omega
    refine ⟨(v+t)+g,by have := δ_plus (v+t) g; omega,?_⟩
    rw [← view_add]
    refine ⟨h',?_,?_⟩
    · intro he
      have e := hsep z (hz.mono (by omega)) h _ (show δ (v+t) 0 ≤ r by omega) he
      rw [e,δ_self] at low
      omega
    · intro he
      rw [view_add] at he
      have le : δ (-s+(v+t)) 0 ≤ r := by
        have ht' := δ_plus (-s) (v+t)
        rw [δ_neg] at ht'
        omega
      have e := hsep z (hz.mono (by omega)) h _ le he
      have e' : v+t = s := by symm; rw [← neg_add_eq_zero]; exact e
      rw [e'] at low
      exact lt_irrefl _ low
  let Q : Plan d := ⟨P.guard+r,b+r,f,U,hf,hl,kept⟩
  refine ⟨Q,b,?_⟩
  intro w x hw hx
  change Proper (P.guard+r) w at hw
  change ∀ g, ¬U (view g w) → x g = f (view g w) at hx
  refine ⟨hw.mono (by omega),?_,?_⟩
  · intro g hg
    rw [hx g (fun h => hg h.1)]
    exact if_neg (fun e => hg (hu _ e))
  · obtain ⟨g,hg,h⟩ := hits w hw
    have hsg : ¬A (view (g+s) w) := by
      intro he
      rw [add_comm,← view_add] at he
      exact hs (hsep _ ((hw.mono (by omega)).at_view _) h _ rs he)
    have hn : ¬ U (view (g+s) w) := by
      intro e
      apply e.2.2
      rw [view_add,show -s+(g+s) = g by abel]
      exact h
    refine ⟨g,hg,?_⟩
    rw [hx g (fun e => e.2.1 h),hx (g+s) hn]
    unfold f
    rw [if_pos h,if_neg hsg,view_add,add_comm s g]
    exact flip_ne _

def Reachable (V : Set (Config d)) : Prop :=
  IsClosed V ∧ ∃ P : Plan d, ∀ w x, Proper P.guard w → P.Fits w x → x ∈ V

theorem refine_code (hd : 0 < d) (V : {A : Set (Config d) // Reachable A})
    (s : Lattice d) : ∃ W : {A : Set (Config d) // Reachable A},
      W.val ⊆ V.val ∧ ∀ x ∈ W.val, shift s x = x → s = 0 := by
  by_cases h : s = 0
  · exact ⟨V,Subset.rfl,fun _ _ _ => h⟩
  obtain ⟨hv,P,hp⟩ := V.property
  obtain ⟨Q,b,hq⟩ := protect hd P h
  have he : Reachable (V.val ∩ Breaks s b) := by
    refine ⟨hv.inter (clopen_breaks _ _).1,Q,?_⟩
    intro w x hw hx
    obtain ⟨hw',hx',hb⟩ := hq w x hw hx
    exact ⟨hp w x hw' hx',hb⟩
  refine ⟨⟨_,he⟩, inter_subset_left,?_⟩
  rintro x ⟨_,g,_,hg⟩ e
  exact (hg (congrFun e g).symm).elim

theorem exhaustion (hd : 0 < d) :
    ∃ V : ℕ → Set (Config d), (∀ n, Reachable (V n)) ∧ Antitone V ∧
      ∀ x ∈ ⋂ n, V n, Free x := by
  classical
  obtain ⟨s,hs⟩ := exists_surjective_nat (Lattice d)
  choose next hnext using refine_code hd
  have hstart : Reachable (univ : Set (Config d)) :=
    ⟨isClosed_univ,Plan.blank d,fun _ _ _ _ => mem_univ _⟩
  let F : ℕ → {A : Set (Config d) // Reachable A} :=
    Nat.rec ⟨univ,hstart⟩ fun n A => next A (s n)
  refine ⟨fun n => (F n).val,fun n => (F n).property,
    antitone_nat_of_succ_le (fun n => (hnext (F n) (s n)).1),?_⟩
  intro x hx g e
  obtain ⟨n,rfl⟩ := hs g
  exact (hnext (F n) (s n)).2 x (mem_iInter.mp hx (n+1)) e

end Coding
end OrientedLatticeShift

open Set OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Coding

variable {d k n : ℕ}

def block (n : ℕ) (x : Config d) (g : Ball d n) : Fin 2 := x g.val

theorem block_eq {x y : Config d} :
    block n x = block n y ↔ ∀ g, δ g 0 ≤ n → x g = y g := by
  exact ⟨fun e g h => congrFun e ⟨g,h⟩,fun e => funext fun g => e g g.property⟩

theorem block_open {P : (Ball d n → Fin 2) → Prop} :
    IsOpen {x : Config d | P (block n x)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨⋂ g : Ball d n, {y : Config d | y g.val = x g.val},?_,?_,
    mem_iInter.mpr fun _ => rfl⟩
  · intro y hy
    have e : block n y = block n x := funext fun g => mem_iInter.mp hy g
    change P (block n y)
    rw [e]
    exact hx
  · exact isOpen_iInter_of_finite fun g =>
      (isOpen_discrete {x g.val}).preimage (f := fun y : Config d => y g.val) (continuous_apply g.val)

def Decides (c : FreePart d → Fin k) (n : ℕ) (p : Ball d n → Fin 2) : Prop :=
  ∀ y z : FreePart d, block n y.val = p → block n z.val = p → c y = c z

def Good (c : FreePart d → Fin k) (n : ℕ) : Set (Config d) :=
  {x | Decides c n (block n x)}

theorem good_mono (c : FreePart d → Fin k) : Monotone (Good c) := by
  intro a b hab x hx y z hy hz
  apply hx y z
  · exact block_eq.mpr fun g h => block_eq.mp hy g (h.trans hab)
  · exact block_eq.mpr fun g h => block_eq.mp hz g (h.trans hab)

theorem good_cover {c : FreePart d → Fin k} (hc : Continuous c) (x : FreePart d) :
    ∃ n, x.val ∈ Good c n := by
  have hop : IsOpen (c ⁻¹' {c x}) := (isOpen_discrete _).preimage hc
  obtain ⟨U,ho,hu⟩ := isOpen_induced_iff.mp hop
  have hx : x.val ∈ U := by
    change x ∈ (Subtype.val ⁻¹' U : Set (FreePart d))
    rw [hu]
    exact rfl
  obtain ⟨I,A,hA,hsub⟩ := isOpen_pi_iff.mp ho _ hx
  let n := I.sup fun g => δ g 0
  have fixed (y : FreePart d) (hy : block n y.val = block n x.val) : c y = c x := by
    change y ∈ c ⁻¹' {c x}
    rw [← hu]
    apply hsub
    intro g hg
    rw [block_eq.mp hy g (Finset.le_sup (f := fun v => δ v 0) hg)]
    exact (hA g hg).2
  exact ⟨n,fun y z hy hz => (fixed _ hy).trans (fixed _ hz).symm⟩

theorem shrink {V : ℕ → Set (Config d)} (hv : ∀ n, IsClosed (V n))
    (hm : Antitone V) {U : Set (Config d)} (ho : IsOpen U)
    (hi : (⋂ n, V n) ⊆ U) : ∃ n, V n ⊆ U := by
  by_contra! h
  have hn (n) : (V n \ U).Nonempty := Set.not_subset.mp (h n)
  have hc (n) : IsClosed (V n \ U) := (hv n).sdiff ho
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => V n \ U) (fun n => sdiff_subset_sdiff (hm (Nat.le_succ n)) Subset.rfl)
      hn (hc 0).isCompact hc
  exact (mem_iInter.mp hx 0).2 (hi (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

theorem bounded (hd : 0 < d) {c : FreePart d → Fin k} (hc : Continuous c) :
    ∃ (n : ℕ) (P : Plan d), ∀ w x, Proper P.guard w → P.Fits w x →
      x ∈ Good c n ∧ ∃ y : FreePart d, block (n+1) y.val = block (n+1) x := by
  obtain ⟨V,hv,hm,hf⟩ := exhaustion hd
  have hcl (n) := (hv n).1
  have cover : (⋂ n, V n) ⊆ ⋃ n, Good c n :=
    fun x hx => mem_iUnion.mpr (good_cover hc ⟨x,hf x hx⟩)
  obtain ⟨n,hn⟩ := (isClosed_iInter hcl).isCompact.elim_directed_cover
    (Good c) (fun _ => block_open) cover (good_mono c).directed_le
  let U := {x : Config d | ∃ y : FreePart d, block (n+1) y.val = block (n+1) x}
  have ho : IsOpen U := block_open (P := fun p => ∃ y : FreePart d, block (n+1) y.val = p)
  obtain ⟨b,hb⟩ := shrink hcl hm ((show IsOpen (Good c n) from block_open).inter ho)
    (fun x hx => ⟨hn hx, ⟨⟨x,hf x hx⟩,rfl⟩⟩)
  obtain ⟨P,hP⟩ := (hv b).2
  exact ⟨n,P,fun w x hw hx => hb (hP w x hw hx)⟩

structure Rule (d : ℕ) (R : Fin k → Fin k → Prop) where
  guard : ℕ
  radius : ℕ
  run : Raw d → Fin k
  locality : ∀ w z, Same radius w z → run w = run z
  legal : ∀ w, Proper guard w → ∀ i : Fin d, R (run w) (run (view (basis i) w))

theorem has_free (d : ℕ) : Nonempty (FreePart d) := by
  classical
  refine ⟨⟨fun t => if t = 0 then 1 else 0,?_⟩⟩
  intro g e
  by_contra h
  have a := congrFun e 0
  simp [shift,h] at a

theorem δ_step (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

theorem tr_block {x y : Config d} (h : block (n+1) x = block (n+1) y) (i : Fin d) :
    block n (shift (basis i) x) = block n (shift (basis i) y) := by
  apply block_eq.mpr
  intro g hg
  exact block_eq.mp h _ ((δ_plus _ _).trans (Nat.add_le_add hg (δ_step i)))

/-- Finite local transfer. The input variables separate a displacement from
every one of its translates. There is no freeness restriction beyond the
finite list of inequalities required by the guard. -/
theorem transfer (hd : 0 < d) {R : Fin k → Fin k → Prop} (h : ContinuousTo d R) :
    Nonempty (Rule d R) := by
  classical
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨n,P,hP⟩ := bounded hd hc
  have select (p : Ball d (n+1) → Fin 2) :
      ∃ x : FreePart d, (∃ y : FreePart d, block (n+1) y.val = p) → block (n+1) x.val = p := by
    by_cases e : ∃ y : FreePart d, block (n+1) y.val = p
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨(has_free d).some,fun h => (e h).elim⟩
  choose read hr using select
  let code (w : Raw d) : Config d := fun g => P.bit (view g w)
  let F (w : Raw d) := read (block (n+1) (code w))
  have hfit (w : Raw d) : P.Fits w (code w) := fun _ _ => rfl
  have heq (w : Raw d) (hw : Proper P.guard w) :
      block (n+1) (F w).val = block (n+1) (code w) :=
    hr _ (hP w _ hw (hfit w)).2
  obtain ⟨b,hb⟩ := P.bLocal
  refine ⟨⟨P.guard,b+(n+1),fun w => c (F w),?_,?_⟩⟩
  · intro w z e
    have eq : block (n+1) (code w) = block (n+1) (code z) :=
      block_eq.mpr fun g hg => hb _ _ (e.at_view (g := g) (by omega))
    unfold F
    rw [eq]
  · intro w hw i
    have hh : code (view (basis i) w) = shift (basis i) (code w) := by
      funext g
      simp only [code,shift,view_add]
    have eg : c (F (view (basis i) w)) = c (translate (basis i) (F w)) := by
      apply (hP _ _ (hw.at_view (basis i)) (hfit _)).1
      · exact block_eq.mpr fun g hg => block_eq.mp (heq _ (hw.at_view _)) g (by omega)
      · rw [hh]
        exact tr_block (heq w hw) _
    rw [eg]
    exact he _ _ ⟨i,rfl⟩

end Coding
end OrientedLatticeShift

open Set OrientedLatticeShift.Grid OrientedLatticeShift.Coding
namespace OrientedLatticeShift
namespace Energy

variable {d k : ℕ}

/-- Break an interval into blocks of length a. Color the first block with
a separate color and alternate two colors through the other blocks. -/
def wave (p a x : ℤ) : Fin 16 :=
  if x % p < a then 2 else if (x % p / a) % 2 = 0 then 0 else 1

theorem wave_period (a p x : ℤ) : wave p a (x+p) = wave p a x := by
  simp [wave,Int.add_emod_right]

theorem wave_step {p a : ℤ} (ha : 0 < a) (hp : 2*a ≤ p) (x : ℤ) :
    wave p a x ≠ wave p a (x+a) := by
  have hp' : 0 < p := by omega
  have hx := Int.emod_nonneg x hp'.ne'
  have hx' := Int.emod_lt_of_pos x hp'
  have e : (x+a) % p = (x % p + a) % p := by
    rw [Int.add_emod x a p,Int.emod_eq_of_lt ha.le (show a < p by omega)]
  unfold wave
  rw [e]
  by_cases h : x % p + a < p
  · rw [Int.emod_eq_of_lt (by omega) h,
      Int.add_ediv_of_dvd_right (a := x % p) (dvd_refl a), Int.ediv_self ha.ne']
    split_ifs <;> omega
  · have he : (x % p + a) % p = x % p + a - p := by
      rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he]
    split_ifs <;> omega

theorem wave_ne {p a : ℤ} (ha : a ≠ 0) (hp : 2*(a.natAbs : ℤ) ≤ p) (x : ℤ) :
    wave p a.natAbs x ≠ wave p a.natAbs (x+a) := by
  have h : (0 : ℤ) < a.natAbs := by omega
  by_cases he : 0 ≤ a
  · simpa [Int.natAbs_of_nonneg he] using wave_step h hp x
  · have eq : x+a+(a.natAbs : ℤ) = x := by omega
    have hx := wave_step h hp (x+a)
    rw [eq] at hx
    exact hx.symm

open Classical in
noncomputable def axis (j : Fin d) (s : Lattice d) : Fin d :=
  if s j ≠ 0 then j else if h : ∃ i, s i ≠ 0 then h.choose else j

theorem axis_nonzero (j : Fin d) {s : Lattice d} (hs : s ≠ 0) : s (axis j s) ≠ 0 := by
  have he : ∃ i, s i ≠ 0 := by
    by_contra! h
    exact hs (funext h)
  unfold axis
  split
  · assumption
  exact he.choose_spec

theorem axis_eq {s : Lattice d} {j : Fin d} (h : s j ≠ 0) : axis j s = j := by
  unfold axis
  rw [if_pos h]

/-- Period p on one side of a horizontal cut and p+1 on the other.
For a displacement transverse to the cut use only the transverse coordinate. -/
noncomputable def strip (p : ℕ) (j : Fin d) : Raw d := fun s x =>
  wave (if s j = 0 ∧ x j ≤ 0 then (p : ℤ) else ↑p+1)
    (s (axis j s)).natAbs (x (axis j s))

theorem strip_valid {p r : ℕ} (hp : 2*r ≤ p) (j : Fin d) : Proper r (strip p j) := by
  intro s hs hb x
  have he := δ_le.mp hb (axis j s)
  rw [Pi.zero_apply] at he
  unfold strip
  have same : (s j = 0 ∧ (x+s) j ≤ 0) = (s j = 0 ∧ x j ≤ 0) := by
    by_cases h : s j = 0 <;> simp [h]
  simp only [same]
  rw [Pi.add_apply]
  apply wave_ne (axis_nonzero j hs)
  split <;> omega

theorem strip_period {p : ℕ} {i j : Fin d} (hij : i ≠ j)
    (s x : Lattice d) (n : ℕ) (hn : n = if x j ≤ 0 then p else p+1) :
    strip p j s (x+n • basis i) = strip p j s x := by
  have ej : (x+n • basis i) j = x j := by simp [basis,hij.symm]
  unfold strip
  rw [ej]
  by_cases h : axis j s = i
  · have hs : s j = 0 := by
      by_contra e
      exact hij (h.symm.trans (axis_eq e))
    have hi : (x+n • basis i) i = x i + n := by simp [basis]
    rw [h,hi,hn]
    simp only [hs,true_and]
    split <;> simp [wave_period]
  · have hi : (x+n • basis i) (axis j s) = x (axis j s) := by simp [basis,h]
    rw [hi]

variable {R : Fin k → Fin k → Prop}

def Panel (R : Fin k → Fin k → Prop) (p q H : ℕ) (f : ℕ → ℕ → Fin k) : Prop :=
  (∀ x y, R (f x y) (f (x+1) y)) ∧ (∀ x y, R (f x y) (f x (y+1))) ∧
  (∀ x, f (x+p) 0 = f x 0) ∧ (∀ x, f (x+q) H = f x H) ∧
  (∀ x y, f (x+p*q) y = f x y)

theorem strip_multiple {i j : Fin d} (hij : i ≠ j) (x s : Lattice d)
    (p a b : ℕ) (ha : a = if x j ≤ 0 then p else p+1) :
    strip p j s (x+(a*b) • basis i) = strip p j s x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,add_smul,← add_assoc,strip_period hij s _ a ?_,ih]
    simpa [basis,hij.symm] using ha

theorem make_panel (L : Rule d R) {p : ℕ} (hp : 2*L.guard ≤ p)
    {i j : Fin d} (hij : i ≠ j) :
    ∃ H f, Panel R p (p+1) H f := by
  let h := L.radius
  let W := strip p j
  let o (x y : ℕ) : Lattice d := x • basis i + ((y : ℤ)-h) • basis j
  let f (x y : ℕ) := L.run (view (o x y) W)
  have hor (x y a : ℕ) : o (x+a) y = a • basis i + o x y := by
    unfold o
    rw [add_smul]
    abel
  have vert (x y : ℕ) : o x (y+1) = basis j + o x y := by
    unfold o
    rw [Nat.cast_add,Nat.cast_one,show (y : ℤ)+1-h = 1+(y-h) by omega,add_smul,one_smul]
    abel
  have pos (x y : ℕ) (g : Lattice d) :
      (g + o x y) j = g j + ((y : ℤ)-h) := by simp [o,basis,hij.symm]
  have same (x y a : ℕ)
      (he : ∀ s g, δ g 0 ≤ h → W s (g + o x y + a • basis i) = W s (g + o x y)) :
      f (x+a) y = f x y := by
    apply L.locality
    intro s g hg
    unfold view
    rw [hor,add_comm (a • basis i),← add_assoc]
    exact he _ _ hg
  refine ⟨2*h+1,f,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold f
    rw [hor,one_smul]
    have he := L.legal (view (o x y) W) ((strip_valid hp j).at_view _) i
    rw [view_add] at he
    exact he
  · intro x y
    unfold f
    rw [vert]
    have he := L.legal (view (o x y) W) ((strip_valid hp j).at_view _) j
    rw [view_add] at he
    exact he
  · intro x
    apply same
    intro s g hg
    apply strip_period hij
    have he := δ_le.mp hg j
    rw [Pi.zero_apply] at he
    rw [pos, if_pos (by omega)]
  · intro x
    apply same
    intro s g hg
    apply strip_period hij
    have he := δ_le.mp hg j
    rw [Pi.zero_apply] at he
    rw [pos, if_neg (by omega)]
  · intro x y
    apply same
    intro s g _
    by_cases he : (g + o x y) j ≤ 0
    · exact strip_multiple hij _ _ _ _ _ (if_pos he).symm
    · rw [mul_comm]
      exact strip_multiple hij _ _ _ _ _ (if_neg he).symm

def Binary (R : Fin k → Fin k → Prop) (w : Fin k → Fin k → ℕ) : Prop :=
  (∀ a b, R a b → w a b ≤ 1) ∧
  ∀ a b c e, R a b → R a c → R b e → R c e → w a b + w b e = w a c + w c e

def total (w : Fin k → Fin k → ℕ) (g : ℕ → Fin k) (p : ℕ) : ℕ :=
  ∑ x ∈ Finset.range p, w (g x) (g (x+1))

theorem total_repeat (w : Fin k → Fin k → ℕ) {g : ℕ → Fin k} {p : ℕ}
    (hg : ∀ x, g (x+p) = g x) (n : ℕ) :
    total w g (n*p) = n * total w g p := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*p),Nat.succ_mul, ← ih]
    unfold total
    rw [Finset.sum_range_add,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm p i,hg,add_right_comm i p 1,hg]

theorem equal_totals {w : Fin k → Fin k → ℕ} (hw : Binary R w)
    {p q H : ℕ} {f : ℕ → ℕ → Fin k} (hf : Panel R p q H f) :
    q * total w (fun x => f x 0) p = p * total w (fun x => f x H) q := by
  obtain ⟨hor,vert,start,finish,cycle⟩ := hf
  let row (y n : ℕ) := total w (fun x => f x y) n
  have strip_sum (y n : ℕ) : row y n + w (f n y) (f n (y+1)) =
      w (f 0 y) (f 0 (y+1)) + row (y+1) n := by
    induction n with
    | zero => simp [row,total]
    | succ n ih =>
      have hs (l : ℕ) : row l (n+1) = row l n + w (f n l) (f (n+1) l) :=
        Finset.sum_range_succ _ _
      rw [hs,hs]
      have e := hw.2 _ _ _ _ (hor n y) (vert n y) (vert (n+1) y) (hor n (y+1))
      omega
  have hrow (y : ℕ) : row 0 (p*q) = row y (p*q) := by
    induction y with
    | zero => rfl
    | succ y ih =>
      have e := strip_sum y (p*q)
      have ec (a) : f (p*q) a = f 0 a := by simpa using cycle 0 a
      rw [ec,ec] at e
      omega
  rw [← total_repeat w (g := fun x => f x 0) start q,
      ← total_repeat w (g := fun x => f x H) finish p,mul_comm q]
  exact hrow H

theorem constant_weight {w : Fin k → Fin k → ℕ} (hw : Binary R w)
    {p H : ℕ} {f : ℕ → ℕ → Fin k} (hf : Panel R p (p+1) H f) :
    ∃ b : ℕ, b ≤ 1 ∧ ∀ i < p, w (f i 0) (f (i+1) 0) = b := by
  let g (i : ℕ) := w (f i 0) (f (i+1) 0)
  let v := ∑ i ∈ Finset.range p, g i
  have h (i : ℕ) (_ : i ∈ Finset.range p) : g i ≤ 1 := hw.1 _ _ (hf.1 i 0)
  have hd : p ∣ v := by
    have e : p ∣ (p+1)*v := ⟨_,equal_totals hw hf⟩
    rw [add_mul,one_mul] at e
    exact (Nat.dvd_add_iff_right (dvd_mul_right p v)).mpr e
  by_cases he : v = 0
  · exact ⟨0,by decide,fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
        (show ∑ i ∈ Finset.range p, g i = 0 from he) i (Finset.mem_range.mpr hi)⟩
  have hle : v ≤ p := by simpa [v] using Finset.sum_le_card_nsmul _ _ _ h
  have hsum : ∑ i ∈ Finset.range p, g i = ∑ _i ∈ Finset.range p, 1 := by
    simpa [v] using le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd)
  exact ⟨1,le_rfl,fun i hi => (Finset.sum_eq_sum_iff_of_le h).mp hsum i (Finset.mem_range.mpr hi)⟩

/-- A rank along edges of a given weight and a clock in each flat part of
the rank. The periods needed here divide six. -/
def Clock (R : Fin k → Fin k → Prop) (w : Fin k → Fin k → ℕ) (b : ℕ)
    (r z : Fin k → ℕ) (m : ℕ) : Prop :=
  (m = 2 ∨ m = 3) ∧
  ∀ x y, R x y → w x y = b →
    r x ≤ r y ∧ (r x = r y → z y = (z x + 1) % m)

theorem no_walk {w : Fin k → Fin k → ℕ} {b : ℕ} {r z : Fin k → ℕ} {m : ℕ}
    (hc : Clock R w b r z m) (t : ℕ) (g : ℕ → Fin k)
    (harc : ∀ i, R (g i) (g (i+1))) (hperiod : g (6*t+1) = g 0)
    (hmono : ∀ i < 6*t+1, w (g i) (g (i+1)) = b) : False := by
  have eq (i : ℕ) (hi : i ≤ 6*t+1) : r (g i) = r (g 0) := by
    have hle (a c : ℕ) (ha : a ≤ c) (hs : c ≤ 6*t+1) : r (g a) ≤ r (g c) := by
      induction c, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ c _ ih =>
        exact (ih (by omega)).trans ((hc.2 _ _ (harc c) (hmono c hs)).1)
    have h := hle i _ hi le_rfl
    rw [hperiod] at h
    exact le_antisymm h (hle 0 _ (Nat.zero_le _) hi)
  have step (i : ℕ) (hi : i < 6*t+1) :
      z (g (i+1)) = (z (g i) + 1) % m :=
    (hc.2 _ _ (harc i) (hmono i hi)).2 ((eq _ (by omega)).trans (eq _ hi).symm)
  have e (i : ℕ) (hi : i < 6*t+1) : z (g (i+1)) = (z (g 0) + (i+1)) % m := by
    induction i with
    | zero => exact step 0 hi
    | succ i ih =>
      rw [step _ hi,ih (by omega),Nat.mod_add_mod,add_assoc]
  have h := e (6*t) (by omega)
  rw [hperiod] at h
  rcases hc.1 with h'|h' <;> rw [h'] at h <;> omega

theorem block {R : Fin k → Fin k → Prop} {w : Fin k → Fin k → ℕ}
    (hw : Binary R w)
    (clock : ∀ b : ℕ, b ≤ 1 → ∃ r z m, Clock R w b r z m)
    (hd : 1 < d) : ¬ContinuousTo d R := by
  intro h
  obtain ⟨L⟩ := transfer (by omega : 0 < d) h
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  let p := 6 * L.guard + 1
  obtain ⟨H,f,hf⟩ := make_panel L (p := p) (by unfold p; omega)
    (show i ≠ j by simp [i,j])
  obtain ⟨b,hb,hm⟩ := constant_weight hw hf
  obtain ⟨r,z,m,hc⟩ := clock b hb
  exact no_walk hc L.guard (fun i => f i 0) (fun i => hf.1 i 0)
    (by simpa [p] using hf.2.2.1 0) hm

end Energy
end OrientedLatticeShift

open OrientedLatticeShift.Coding OrientedLatticeShift.Energy

namespace OrientedLatticeShift

namespace Signals

variable {d k : ℕ}

/-- A Boolean signal on three consecutive entries moves one step to the
left on every two-row strip. Each of its two constant subshifts has a
strict rank on pairs. -/
def Transport (R : Fin k → Fin k → Prop) (M : Fin k → Fin k → Fin k → Bool) : Prop :=
  ∀ a b, R a b → ∀ c, R b c → ∀ e, R a e → ∀ f, R b f → R e f →
    ∀ u, R u e → (∃ v, R v a ∧ R v u) → (∃ v, R c v ∧ R f v) →
      M a b c = M u e f

def Increasing (R : Fin k → Fin k → Prop) (M : Fin k → Fin k → Fin k → Bool)
    (L : Bool → Fin k → Fin k → ℕ) : Prop :=
  ∀ a b, R a b → ∀ c, R b c → L (M a b c) a b < L (M a b c) b c

theorem block {R : Fin k → Fin k → Prop} {M : Fin k → Fin k → Fin k → Bool}
    {L : Bool → Fin k → Fin k → ℕ} (ht : Transport R M) (hl : Increasing R M L)
    (hd : 1 < d) : ¬ContinuousTo d R := by
  intro h
  obtain ⟨F⟩ := transfer (by omega : 0 < d) h
  let p := 2 * F.guard + 1
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  obtain ⟨H,f,hor,vert,start,finish,_⟩ := make_panel F (p := p) (by unfold p; omega)
    (show i ≠ j by simp [i,j])
  let m (x y : ℕ) := M (f x y) (f (x+1) y) (f (x+2) y)
  have step (x y : ℕ) : m (x+1) y = m x (y+1) :=
    ht _ _ (hor (x+1) y) _ (hor (x+2) y) _ (vert (x+1) y) _ (vert (x+2) y)
      (hor (x+1) (y+1)) _ (hor x (y+1)) ⟨_,hor x y, vert x y⟩
      ⟨_,vert (x+3) y,hor (x+2) (y+1)⟩
  have travel (x y : ℕ) : m x y = m (x+y) 0 := by
    induction y generalizing x with
    | zero => rfl
    | succ y ih => rw [← step,ih,show x+1+y = x+(y+1) by omega]
  have per (x : ℕ) : m (x+p) H = m x H := by
    rw [travel (x+p) H,travel x H,add_right_comm x p H]
    unfold m
    rw [add_right_comm (x+H) p 1,add_right_comm (x+H) p 2,start,start,start]
  have per' (x : ℕ) : m (x+(p+1)) H = m x H := by
    unfold m
    rw [add_right_comm x (p+1) 1,add_right_comm x (p+1) 2,finish,finish,finish]
  have const (x : ℕ) : m x H = m 0 H := by
    induction x with
    | zero => rfl
    | succ x ih => rw [← per,show x+1+p = x+(p+1) by omega,per',ih]
  let r (x) := L (m 0 H) (f x H) (f (x+1) H)
  have hr (x : ℕ) : r x < r (x+1) := by
    unfold r
    rw [← const x]
    exact hl _ _ (hor x H) _ (hor (x+1) H)
  have e : r 0 < r (0+(p+1)) := strictMono_nat_of_lt_succ hr (by omega)
  unfold r at e
  rw [add_right_comm 0 (p+1) 1,finish,finish] at e
  exact lt_irrefl _ e

end Signals
end OrientedLatticeShift

open OrientedLatticeShift

namespace OrientedLatticeShift
namespace Check

variable {d k : ℕ}

/-- Row-major bit matrices and vectors of four-bit entries. -/
def bit (A i : ℕ) : ℕ := (A >>> i) &&& 1

def arc (k A : ℕ) (a b : Fin k) : Prop := bit A (k * a.val + b.val) = 1

instance arcDec (k A : ℕ) : DecidableRel (arc k A) :=
  fun a b => inferInstanceAs (Decidable (bit A (k*a.val+b.val) = 1))

def weight (A : ℕ) (a b : Fin k) : ℕ := bit A (k * a.val + b.val)

def entry (A : ℕ) (a : Fin k) : ℕ := (A >>> (4 * a.val)) &&& 15

def No (d k A : ℕ) : Prop :=
  ∀ R : Fin k → Fin k → Prop, Oriented R → (∀ a b, R a b → arc k A a b) →
    ¬ContinuousTo d R

theorem exact_no {A : ℕ} (h : ¬ContinuousTo d (arc k A)) : No d k A := by
  rintro R _ hr ⟨c,hc,he⟩
  exact h ⟨c,hc,fun x y hxy => hr _ _ (he _ _ hxy)⟩

def EnergyOK (k A W r z m s u n : ℕ) : Prop :=
  Energy.Binary (arc k A) (weight W) ∧
  Energy.Clock (arc k A) (weight W) 0 (entry r) (entry z) m ∧
  Energy.Clock (arc k A) (weight W) 1 (entry s) (entry u) n

set_option synthInstance.maxSize 1024 in
instance energyDec (k A W r z m s u n : ℕ) :
    Decidable (EnergyOK k A W r z m s u n) := by
  unfold EnergyOK Energy.Binary Energy.Clock
  infer_instance

theorem fromEnergy {A : ℕ} (hd : 1 < d) (W r z m s u n : ℕ)
    (h : EnergyOK k A W r z m s u n) : No d k A := by
  apply exact_no
  apply Energy.block h.1 _ hd
  intro b hb
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
  · exact ⟨_,_,_,h.2.1⟩
  · exact ⟨_,_,_,h.2.2⟩

def flag (A : ℕ) (a b c : Fin k) : Bool :=
  bit A (k * (k * a.val + b.val) + c.val) == 1

def rank (P Q : ℕ) (v : Bool) (a b : Fin k) : ℕ :=
  ((if v then Q else P) >>> (4 * (k * a.val + b.val))) &&& 15

def SignalOK (k A M P Q : ℕ) : Prop :=
  Signals.Transport (arc k A) (flag M) ∧ Signals.Increasing (arc k A) (flag M) (rank P Q)

instance signalDec (k A M P Q : ℕ) : Decidable (SignalOK k A M P Q) := by
  unfold SignalOK Signals.Transport Signals.Increasing
  infer_instance

theorem fromSignal {A : ℕ} (hd : 1 < d) (M P Q : ℕ) (h : SignalOK k A M P Q) :
    No d k A :=
  exact_no (Signals.block h.1 h.2 hd)

theorem trim {A B : ℕ} (h : No d k B)
    (sub : ∀ x y, arc k A x y → (∃ z, arc k A z x) →
      (∃ z, arc k A y z) → arc k B x y) : No d k A := by
  rintro R ho hi ⟨c,hc,he⟩
  let T (x y : Fin k) := R x y ∧ arc k B x y
  apply h T ⟨fun _ e => ho.1 _ e.1,fun _ _ e f => ho.2 _ _ e.1 f.1⟩
    (fun _ _ e => e.2)
  refine ⟨c,hc,?_⟩
  rintro x y ⟨i,hy⟩
  have hxy := he x y ⟨i,hy⟩
  refine ⟨hxy,sub _ _ (hi _ _ hxy) ?_ ?_⟩
  · refine ⟨_,hi _ _ (he (translate (-(basis i)) x) x ⟨i,?_⟩)⟩
    apply Subtype.ext
    funext g
    simp [translate,shift]
  · exact ⟨_,hi _ _ (he y _ ⟨i,rfl⟩)⟩

/-- A step in the finite case split. Each branch removes one directed arc.
It may relabel vertices before continuing with the remaining cases. -/
def numbering (k p : ℕ) (i : Fin k) : Fin k :=
  ⟨entry p i % k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Sub (k A x y B p : ℕ) : Prop :=
  (∀ a b, numbering k p a = numbering k p b → a = b) ∧
  (∀ a b, arc k A a b → ¬ (a.val = x ∧ b.val = y) →
    arc k B (numbering k p a) (numbering k p b))

instance subDec (k A x y B p : ℕ) : Decidable (Sub k A x y B p) := by
  unfold Sub
  infer_instance

theorem part {A x y B p : ℕ} (hs : Sub k A x y B p) (h : No d k B)
    {R : Fin k → Fin k → Prop} (ho : Oriented R) (hi : ∀ a b, R a b → arc k A a b)
    (hne : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)) : ¬ContinuousTo d R := by
  rintro ⟨c,hc,he⟩
  let f := numbering k p
  let T (i j : Fin k) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  apply h T
  · constructor
    · rintro _ ⟨a,b,h,rfl,e⟩
      exact ho.1 _ ((hs.1 _ _ e) ▸ h)
    · rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
      obtain rfl := hs.1 _ _ e
      obtain rfl := hs.1 _ _ e'
      exact ho.2 _ _ h l
  · rintro _ _ ⟨a,b,h,rfl,rfl⟩
    exact hs.2 _ _ (hi _ _ h) (hne _ _ h)
  · exact ⟨f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩

theorem branch {A B C : ℕ} (x y p q : ℕ) (hb : No d k B) (hc : No d k C)
    (hs : Sub k A x y B p ∧ Sub k A y x C q) : No d k A := by
  intro R ho hi
  by_cases he : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)
  · exact part hs.1 hb ho hi he
  push Not at he
  obtain ⟨a,b,h,rfl,rfl⟩ := he
  apply part hs.2 hc ho hi
  rintro s t e ⟨es,et⟩
  obtain rfl := Fin.ext es
  obtain rfl := Fin.ext et
  exact ho.2 _ _ h e

theorem pad {n : ℕ} (h : HasContinuous d k) (le : k ≤ n) :
    HasContinuous d n := by
  obtain ⟨R,ho,c,hc,he⟩ := h
  let f := Fin.castLE le
  have hi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  let T (i j : Fin n) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  refine ⟨T,?_,f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩
  constructor
  · rintro _ ⟨a,b,h,rfl,e⟩
    obtain rfl := hi e
    exact ho.1 _ h
  · rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
    obtain rfl := hi e
    obtain rfl := hi e'
    exact ho.2 _ _ h l

theorem exclude {A n : ℕ} (h : No d n A)
    (full : ∀ a b : Fin n, a ≠ b → arc n A a b)
    (hc : HasContinuous d k) : n+1 ≤ k := by
  by_contra! hle
  obtain ⟨R,ho,he⟩ := pad hc (show k ≤ n by omega)
  apply h R ho _ he
  intro a b e
  apply full
  rintro rfl
  exact ho.1 _ e

end Check
end OrientedLatticeShift

/-! Signed words with a specified symmetric independence relation.
The first equivalence below only interchanges adjacent independent letters.
Cancellation is introduced separately. -/

namespace OrientedLatticeShift
namespace Trace

class Alphabet (L : Type) where
  bar : L → L
  inv_inv : ∀ a, bar (bar a) = a
  ne : ∀ a, bar a ≠ a
  independent : L → L → Prop
  irrefl : ∀ a, ¬independent a a
  symm : ∀ {a b}, independent a b → independent b a
  inv : ∀ {a b}, independent (bar a) b ↔ independent a b

export Alphabet (bar independent)
attribute [simp] Alphabet.inv_inv

variable {L : Type} [Alphabet L] {a b : L} {u v w : List L}

theorem independent_swap : independent a b ↔ independent b a :=
  ⟨Alphabet.symm, Alphabet.symm⟩

@[simp] theorem ind_bar : independent (bar a) b ↔ independent a b := Alphabet.inv

@[simp] theorem ind_bar' : independent a (bar b) ↔ independent a b := by
  rw [independent_swap,ind_bar,independent_swap]

theorem ind_ne (h : independent a b) : a ≠ b := by
  rintro rfl
  exact Alphabet.irrefl _ h

def Clear (a : L) (u : List L) : Prop := ∀ b ∈ u, independent a b

@[simp] theorem clear_nil : Clear a [] := by simp [Clear]
@[simp] theorem clear_cons : Clear a (b::u) ↔ independent a b ∧ Clear a u := by
  simp [Clear]
@[simp] theorem clear_append : Clear a (u++v) ↔ Clear a u ∧ Clear a v := by
  simp [Clear,or_imp,forall_and]
@[simp] theorem clear_bar : Clear (bar a) u ↔ Clear a u := by simp [Clear]

inductive Shuffle : List L → List L → Prop
  | nil : Shuffle [] []
  | cons (a : L) {u v : List L} (h : Shuffle u v) : Shuffle (a::u) (a::v)
  | swap {a b : L} (h : independent a b) (u : List L) : Shuffle (a::b::u) (b::a::u)
  | trans {u v w : List L} (h : Shuffle u v) (l : Shuffle v w) : Shuffle u w

namespace Shuffle

@[refl] theorem refl (u : List L) : Shuffle u u := by
  induction u with
  | nil => exact nil
  | cons a _ ih => exact cons a ih

@[symm] theorem symm (h : Shuffle u v) : Shuffle v u := by
  induction h with
  | nil => exact nil
  | cons x _ ih => exact cons x ih
  | swap e w => exact swap (Alphabet.symm e) w
  | trans _ _ h k => exact k.trans h

theorem perm (h : Shuffle u v) : u.Perm v := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap _ w => exact .swap _ _ w
  | trans _ _ h k => exact h.trans k

theorem len (h : Shuffle u v) : u.length = v.length := h.perm.length_eq

theorem clear (h : Shuffle u v) : Clear a u ↔ Clear a v := by
  simp only [Clear,h.perm.mem_iff]

theorem left (p : List L) (h : Shuffle u v) : Shuffle (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons x _ ih => exact cons x ih

theorem right (h : Shuffle u v) (p : List L) : Shuffle (u++p) (v++p) := by
  induction h with
  | nil => exact refl p
  | cons x _ ih => exact cons x ih
  | swap e w => exact swap e (w++p)
  | trans _ _ h k => exact h.trans k

theorem append (h : Shuffle u v) {x y : List L} (l : Shuffle x y) : Shuffle (u++x) (v++y) :=
  (h.right x).trans (l.left v)

theorem slide (h : Clear a u) (v : List L) : Shuffle (u++a::v) (a::(u++v)) := by
  induction u with
  | nil => exact refl _
  | cons x u ih =>
    obtain ⟨e,f⟩ := clear_cons.mp h
    exact (cons x (ih f)).trans (swap (Alphabet.symm e) _)

end Shuffle

/-- Keep only a dependent alphabet. Such projections are unchanged by shuffles. -/
def Test (P : L → Prop) : Prop := ∀ a b, P a → P b → ¬independent a b

open Classical in
noncomputable def read (P : L → Prop) (u : List L) : List L :=
  u.filter fun a => decide (P a)

section
omit [Alphabet L]
@[simp] theorem read_nil (P : L → Prop) : read P [] = [] := rfl

open Classical in
theorem read_cons (P : L → Prop) (a : L) (u : List L) :
    read P (a::u) = if P a then a::read P u else read P u := by
  classical
  by_cases h : P a <;> simp [read,h]

@[simp] theorem read_append (P : L → Prop) (u v : List L) :
    read P (u++v) = read P u ++ read P v := by simp [read]

@[simp] theorem read_mem {P : L → Prop} : a ∈ read P u ↔ a ∈ u ∧ P a := by simp [read]

end

theorem Shuffle.read_eq (h : Shuffle u v) {P : L → Prop} (hp : Test P) :
    read P u = read P v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [read_cons,ih]
  | @swap a b e w =>
    by_cases ha : P a
    · have hb : ¬P b := fun hb => hp a b ha hb e
      simp [read_cons,ha,hb]
    simp [read_cons,ha]
  | trans _ _ h k => exact h.trans k

def Agree (u v : List L) : Prop := ∀ P, Test P → read P u = read P v

theorem pair_test (h : ¬ independent a b) : Test (fun x => x = a ∨ x = b) := by
  rintro _ _ (rfl|rfl) (rfl|rfl)
  · exact Alphabet.irrefl _
  · exact h
  · exact fun e => h (Alphabet.symm e)
  · exact Alphabet.irrefl _

theorem Agree.cons_cancel (h : Agree (a::u) (a::v)) : Agree u v := by
  intro P hp
  have e := h P hp
  by_cases ha : P a <;> simpa [read_cons,ha] using e

/-- A letter may be moved to the front exactly when every projection testing
that letter begins there. -/
def First (a : L) (u : List L) : Prop :=
  ∀ P, Test P → P a → ∃ z, read P u = a::z

theorem first_cons_self (a : L) (u : List L) : First a (a::u) := by
  intro P _ h
  exact ⟨read P u,by simp [read_cons,h]⟩

theorem first_nil (a : L) : ¬First a [] := by
  intro h
  obtain ⟨w,e⟩ := h _ (pair_test (Alphabet.irrefl a)) (Or.inl rfl)
  contradiction

theorem first_cons : First a (b::u) ↔ b = a ∨ independent a b ∧ First a u := by
  constructor
  · intro h
    by_cases e : independent a b
    · right
      refine ⟨e,?_⟩
      intro P hp ha
      have hb : ¬ P b := fun hb => hp _ _ ha hb e
      simpa [read_cons,hb] using h P hp ha
    left
    obtain ⟨w,l⟩ := h _ (pair_test e) (Or.inl rfl)
    simp [read_cons] at l
    exact l.1
  · rintro (rfl|⟨e,h⟩)
    · exact first_cons_self _ _
    intro P hp ha
    have hb : ¬ P b := fun hb => hp _ _ ha hb e
    simpa [read_cons,hb] using h P hp ha

theorem first_append : First a (u++v) ↔ First a u ∨ Clear a u ∧ First a v := by
  induction u with
  | nil => simp [first_nil]
  | cons x u ih =>
    simp only [List.cons_append,first_cons,ih,clear_cons]
    tauto

theorem First.expose (h : First a u) : ∃ v, Shuffle u (a::v) := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons b u ih =>
    rcases first_cons.mp h with rfl|⟨he,h⟩
    · exact ⟨_,.refl _⟩
    obtain ⟨v,hv⟩ := ih h
    exact ⟨b::v,(hv.cons b).trans (.swap (Alphabet.symm he) _)⟩

theorem Agree.first (h : Agree u v) (a : L) : First a u ↔ First a v := by
  unfold First
  constructor <;> intro l P hp ha
  · rw [← h P hp]; exact l P hp ha
  · rw [h P hp]; exact l P hp ha

theorem Shuffle.agree (h : Shuffle u v) : Agree u v := fun _ hp => h.read_eq hp

theorem Shuffle.first (h : Shuffle u v) (a : L) : First a u ↔ First a v := h.agree.first a

theorem Agree.shuffle (h : Agree u v) : Shuffle u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .nil
    | cons b v => exact (first_nil b ((h.first b).mpr (first_cons_self _ _))).elim
  | cons a u ih =>
    obtain ⟨w,e⟩ := ((h.first a).mp (first_cons_self _ _)).expose
    have hh : Agree (a::u) (a::w) := fun _ hp => (h _ hp).trans (e.read_eq hp)
    exact ((ih hh.cons_cancel).cons a).trans e.symm

theorem Shuffle.cons_cancel (h : Shuffle (a::u) (a::v)) : Shuffle u v :=
  h.agree.cons_cancel.shuffle

theorem Shuffle.left_cancel {p : List L} (h : Shuffle (p++u) (p++v)) : Shuffle u v := by
  apply Agree.shuffle
  intro P hp
  have e := h.read_eq hp
  simp only [read_append] at e
  exact List.append_cancel_left e

theorem Shuffle.right_cancel {p : List L} (h : Shuffle (u++p) (v++p)) : Shuffle u v := by
  apply Agree.shuffle
  intro P hp
  have e := h.read_eq hp
  simp only [read_append] at e
  exact List.append_cancel_right e

theorem First.mem (h : First a u) : a ∈ u := by
  obtain ⟨p,hp⟩ := h.expose
  exact hp.perm.mem_iff.mpr (by simp)

theorem First.compare (h : First a u) (k : First b u) : a = b ∨ independent a b := by
  obtain ⟨w,e⟩ := h.expose
  rcases first_cons.mp ((e.first _).mp k) with l|⟨l,_⟩
  · exact Or.inl l
  · exact Or.inr (Alphabet.symm l)

theorem Shuffle.reverse (h : Shuffle u v) : Shuffle u.reverse v.reverse := by
  apply Agree.shuffle
  intro P hp
  have e := congrArg List.reverse (h.read_eq hp)
  simpa [read,List.filter_reverse] using e

def Last (a : L) (u : List L) : Prop := First a u.reverse

theorem Last.mem (h : Last a u) : a ∈ u := List.mem_reverse.mp (First.mem h)

theorem Last.expose (h : Last a u) : ∃ v, Shuffle u (v++[a]) := by
  obtain ⟨v,e⟩ := First.expose h
  exact ⟨v.reverse,by simpa using e.reverse⟩

theorem Shuffle.last (h : Shuffle u v) (a : L) : Last a u ↔ Last a v :=
  h.reverse.first _

theorem last_append : Last a (u++v) ↔ Last a v ∨ Clear a v ∧ Last a u := by
  simp [Last,first_append,Clear]

@[simp] theorem last_one : Last a [b] ↔ b = a := by
  simp [Last,first_cons,first_nil]

theorem last_cons : Last a (b::u) ↔ Last a u ∨ Clear a u ∧ b = a := by
  simpa only [List.singleton_append,last_one] using (last_append (a := a) (u := [b]) (v := u))

def Reduced : List L → Prop
  | [] => True
  | a::u => Reduced u ∧ ¬ First (bar a) u

@[simp] theorem red_nil : Reduced ([] : List L) := trivial

theorem red_cons : Reduced (a::u) ↔ Reduced u ∧ ¬First (bar a) u := by rw [Reduced]

theorem Shuffle.red (h : Shuffle u v) : Reduced u ↔ Reduced v := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [red_cons,red_cons,ih,h.first]
  | @swap a b e w =>
    have ea : a ≠ bar b := by
      intro h
      rw [h,ind_bar] at e
      exact Alphabet.irrefl _ e
    have eb : b ≠ bar a := by
      intro h
      rw [h,ind_bar'] at e
      exact Alphabet.irrefl _ e
    simp only [red_cons,first_cons,ea,eb,ind_bar,e,Alphabet.symm e]
    tauto
  | trans _ _ ih ik => exact ih.trans ik

/-- A cancellation across a concatenation amounts to adjacent inverse
choices at the ends of the two traces. -/
theorem reduced_join : Reduced (u++v) ↔
    Reduced u ∧ Reduced v ∧ ∀ a, Last a u → ¬ First (bar a) v := by
  induction u with
  | nil => simp [Last,first_nil]
  | cons x u ih =>
    rw [List.cons_append,red_cons,ih,first_append,red_cons]
    constructor
    · rintro ⟨⟨h,k,l⟩,f⟩
      refine ⟨⟨h,fun e => f (Or.inl e)⟩,k,?_⟩
      intro a e he
      rcases last_cons.mp e with e|⟨eu,rfl⟩
      · exact l _ e he
      exact f (Or.inr ⟨clear_bar.mpr eu,he⟩)
    · rintro ⟨⟨h,e⟩,k,l⟩
      refine ⟨⟨h,k,fun a ha => l a (last_cons.mpr (Or.inl ha))⟩,?_⟩
      rintro (he|⟨he,hh⟩)
      · exact e he
      exact l x (last_cons.mpr (Or.inr ⟨clear_bar.mp he,rfl⟩)) hh

theorem Reduced.left (h : Reduced (u++v)) : Reduced u := (reduced_join.mp h).1
theorem Reduced.right (h : Reduced (u++v)) : Reduced v := (reduced_join.mp h).2.1

theorem Reduced.reverse (h : Reduced u) : Reduced u.reverse := by
  induction u with
  | nil => exact red_nil
  | cons x u ih =>
    obtain ⟨hu,hf⟩ := red_cons.mp h
    rw [List.reverse_cons,reduced_join]
    refine ⟨ih hu,by simp [red_cons,first_nil],?_⟩
    intro a ha he
    have eq : x = bar a := by simpa [first_cons,first_nil] using he
    apply hf
    rw [eq,Alphabet.inv_inv]
    simpa [Last] using ha

end Trace
end OrientedLatticeShift

/-!
The partially commutative group of words. The normal form algorithm deletes
only forced cancellations. In particular it can be used with partial actions.
-/

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L : Type} [Alphabet L] {a b : L} {u v w : List L}

open Classical in
def push (a : L) (u : List L) : List L :=
  if h : First (bar a) u then h.expose.choose else a::u

theorem push_pop (h : Shuffle u (bar a::v)) : Shuffle (push a u) v := by
  have e := (h.first _).mpr (first_cons_self _ _)
  rw [push,dif_pos e]
  exact (e.expose.choose_spec.symm.trans h).cons_cancel

theorem push_keep (h : ¬ First (bar a) u) : push a u = a::u := by
  rw [push,dif_neg h]

theorem push_cases (a : L) (u : List L) :
    (¬First (bar a) u ∧ push a u = a::u) ∨ Shuffle u (bar a::push a u) := by
  by_cases h : First (bar a) u
  · right
    rw [push,dif_pos h]
    exact h.expose.choose_spec
  exact Or.inl ⟨h,push_keep h⟩

theorem Shuffle.push_eq (h : Shuffle u v) (a : L) : Shuffle (push a u) (push a v) := by
  rcases push_cases a u with ⟨e,k⟩|k
  · rw [k,push_keep (mt (h.first _).mpr e)]
    exact h.cons _
  exact (push_pop (h.symm.trans k)).symm

theorem Reduced.push_red (h : Reduced u) (a : L) : Reduced (push a u) := by
  rcases push_cases a u with ⟨e,k⟩|k
  · rw [k]; exact red_cons.mpr ⟨h,e⟩
  exact (red_cons.mp (k.red.mp h)).1

theorem push_inv (h : Reduced u) (a : L) : Shuffle (push a (push (bar a) u)) u := by
  rcases push_cases (bar a) u with ⟨_,k⟩|k
  · rw [k]
    exact push_pop (.refl _)
  rw [Alphabet.inv_inv] at k
  rw [push_keep (red_cons.mp (k.red.mp h)).2]
  exact k.symm

theorem push_swap_pop (hab : independent a b) (ha : First (bar a) u) :
    Shuffle (push a (push b u)) (push b (push a u)) := by
  obtain ⟨w,h⟩ := ha.expose
  have ih : independent (bar b) (bar a) := by simpa using Alphabet.symm hab
  have ib : independent b (bar a) := by simpa using Alphabet.symm hab
  have e : Shuffle (push b u) (bar a::push b w) := by
    rcases push_cases b w with ⟨f,k⟩|k
    · have g : ¬First (bar b) u := by
        rw [h.first,first_cons]
        exact fun hh => hh.elim (Ne.symm (ind_ne ih)) (fun z => f z.2)
      rw [push_keep g,k]
      exact (h.cons b).trans (.swap ib w)
    exact push_pop ((h.trans (k.cons _)).trans (.swap (Alphabet.symm ih) _))
  exact (push_pop e).trans ((push_pop h).push_eq b).symm

theorem push_swap (hab : independent a b) (u : List L) :
    Shuffle (push a (push b u)) (push b (push a u)) := by
  by_cases ha : First (bar a) u
  · exact push_swap_pop hab ha
  by_cases hb : First (bar b) u
  · exact (push_swap_pop (Alphabet.symm hab) hb).symm
  have ia : independent (bar a) b := ind_bar.mpr hab
  have ib : independent (bar b) a := ind_bar.mpr (Alphabet.symm hab)
  rw [push_keep ha,push_keep hb,push_keep,push_keep]
  · exact .swap hab _
  · rw [first_cons]; exact fun h => h.elim (Ne.symm (ind_ne ib)) (fun z => hb z.2)
  rw [first_cons]; exact fun h => h.elim (Ne.symm (ind_ne ia)) (fun z => ha z.2)

def normal : List L → List L
  | [] => []
  | a::u => push a (normal u)

@[simp] theorem normal_nil : normal ([] : List L) = [] := rfl

@[simp] theorem normal_cons (a : L) (u : List L) : normal (a::u) = push a (normal u) := rfl

theorem normal_red (u : List L) : Reduced (normal u) := by
  induction u with
  | nil => exact red_nil
  | cons x u ih => exact ih.push_red x

theorem Reduced.normal_eq (h : Reduced u) : normal u = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨e,f⟩ := red_cons.mp h
    rw [normal_cons,ih e,push_keep f]

theorem normal_short (u : List L) : (normal u).length ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    rw [normal_cons,List.length_cons]
    rcases push_cases a (normal u) with ⟨_,k⟩|k
    · rw [k,List.length_cons]; omega
    have e := k.len
    rw [List.length_cons] at e
    omega

/-- Word equivalence permits both cancellations and insertions. -/
inductive Rel : List L → List L → Prop
  | refl (u : List L) : Rel u u
  | cons (a : L) {u v : List L} (h : Rel u v) : Rel (a::u) (a::v)
  | swap {a b : L} (h : independent a b) (u : List L) : Rel (a::b::u) (b::a::u)
  | pop (a : L) (u : List L) : Rel (a::bar a::u) u
  | symm {u v : List L} (h : Rel u v) : Rel v u
  | trans {u v w : List L} (h : Rel u v) (k : Rel v w) : Rel u w

theorem Shuffle.rel (h : Shuffle u v) : Rel u v := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact .cons x ih
  | swap e w => exact .swap e w
  | trans _ _ h k => exact .trans h k

theorem Rel.canonical (h : Rel u v) : Shuffle (normal u) (normal v) := by
  induction h with
  | refl => exact .refl _
  | cons x _ ih => exact ih.push_eq x
  | swap e w => exact push_swap e _
  | pop x w => exact push_inv (normal_red w) x
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

theorem rel_normal (u : List L) : Rel u (normal u) := by
  induction u with
  | nil => exact .refl _
  | cons x u ih =>
    rw [normal_cons]
    refine (ih.cons x).trans ?_
    rcases push_cases x (normal u) with ⟨_,k⟩|k
    · rw [k]; exact .refl _
    exact (k.rel.cons _).trans (.pop _ _)

theorem Rel.left (p : List L) (h : Rel u v) : Rel (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons x _ ih => exact .cons x ih

theorem Rel.right (h : Rel u v) (p : List L) : Rel (u++p) (v++p) := by
  induction h with
  | refl => exact .refl _
  | cons x _ ih => exact .cons x ih
  | swap e w => exact .swap e (w++p)
  | pop x w => exact .pop x (w++p)
  | symm _ ih => exact .symm ih
  | trans _ _ h k => exact .trans h k

theorem Rel.append (h : Rel u v) {x y : List L} (l : Rel x y) : Rel (u++x) (v++y) :=
  (h.right x).trans (l.left v)

def back (u : List L) := u.reverse.map bar

@[simp] theorem back_nil : back ([] : List L) = [] := rfl
@[simp] theorem back_cons : back (a::u) = back u ++ [bar a] := by
  simp only [back,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
@[simp] theorem back_append : back (u++v) = back v ++ back u := by
  simp only [back,List.reverse_append,List.map_append]
@[simp] theorem back_back : back (back u) = u := by
  induction u <;> simp [*]
@[simp] theorem length_back : (back u).length = u.length := by simp [back]

theorem back_left (u : List L) : Rel (back u ++ u) [] := by
  induction u with
  | nil => exact .refl _
  | cons a u ih =>
    rw [back_cons,List.append_assoc,List.singleton_append]
    have h := Rel.pop (bar a) u
    rw [Alphabet.inv_inv] at h
    exact (h.left _).trans ih

def wordSetoid (L : Type) [Alphabet L] : Setoid (List L) :=
  ⟨Rel,Rel.refl,@Rel.symm _ _,@Rel.trans _ _⟩

def G (L : Type) [Alphabet L] := Quotient (wordSetoid L)

def word (u : List L) : G L := Quotient.mk _ u

theorem Rel.eq (h : Rel u v) : word u = word v := Quotient.sound h

theorem Shuffle.eq (h : Shuffle u v) : word u = word v := h.rel.eq

theorem eq_rel (h : word u = word v) : Rel u v := Quotient.exact h

theorem Reduced.unique (hu : Reduced u) (hv : Reduced v) (h : word u = word v) :
    Shuffle u v := by
  simpa only [hu.normal_eq,hv.normal_eq] using (eq_rel h).canonical

theorem exists_word (g : G L) : ∃ u, word u = g := by
  refine Quotient.inductionOn g ?_
  exact fun u => ⟨u,rfl⟩

def rep (g : G L) : List L := normal (exists_word g).choose
theorem rep_red (g : G L) : Reduced (rep g) := normal_red _

@[simp] theorem word_rep (g : G L) : word (rep g) = g :=
  (rel_normal _).eq.symm.trans (exists_word g).choose_spec

instance : One (G L) := ⟨word []⟩
instance : Mul (G L) :=
  ⟨Quotient.lift₂ (fun u v : List L => word (u++v)) (fun _ _ _ _ h k =>
    (Rel.append h k).eq)⟩
instance : Inv (G L) := ⟨fun g => word (back (rep g))⟩

@[simp] theorem word_nil : word ([] : List L) = 1 := rfl
theorem word_append (u v : List L) : word (u++v) = word u * word v := rfl

instance : Group (G L) where
  mul_assoc g h k := by
    obtain ⟨u,rfl⟩ := exists_word g
    obtain ⟨v,rfl⟩ := exists_word h
    obtain ⟨w,rfl⟩ := exists_word k
    simp only [← word_append,List.append_assoc]
  one_mul g := by
    obtain ⟨u,rfl⟩ := exists_word g
    rfl
  mul_one g := by
    obtain ⟨u,rfl⟩ := exists_word g
    change word (u++[]) = _
    rw [List.append_nil]
  inv_mul_cancel g := by
    change word (back (rep g)) * g = 1
    simpa only [word_append,word_rep,word_nil] using (back_left (rep g)).eq

@[simp] theorem word_back (u : List L) : word (back u) = (word u)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (back_left u).eq).symm

def gen (a : L) := word [a]

theorem word_cons (a : L) (u : List L) : word (a::u) = gen a * word u := rfl

@[simp] theorem gen_bar (a : L) : gen (bar a) = (gen a)⁻¹ := word_back [a]

theorem gen_swap (h : independent a b) : gen a * gen b = gen b * gen a :=
  (Shuffle.swap h []).eq

def len (g : G L) := (rep g).length

theorem Reduced.length_eq (h : Reduced u) : len (word u) = u.length :=
  ((rep_red _).unique h (word_rep _)).len

theorem len_le (u : List L) : len (word u) ≤ u.length := by
  rw [(rel_normal u).eq,(normal_red _).length_eq]
  exact normal_short _

@[simp] theorem len_one : len (1 : G L) = 0 := red_nil.length_eq

@[simp] theorem gen_len (a : L) : len (gen a) = 1 :=
  Reduced.length_eq (u := [a]) (by simp [red_cons,first_nil])

theorem len_pos {g : G L} : 0 < len g ↔ g ≠ 1 := by
  constructor
  · rintro e rfl; simp at e
  intro h
  by_contra e
  apply h
  have er : rep g = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt e))
  rw [← word_rep g,er,word_nil]

theorem len_mul (g h : G L) : len (g*h) ≤ len g + len h := by
  simpa only [word_append,word_rep,List.length_append,len] using len_le (rep g ++ rep h)

theorem len_inv_le (g : G L) : len g⁻¹ ≤ len g := by
  simpa only [word_back,word_rep,length_back,len] using len_le (back (rep g))

@[simp] theorem len_inv (g : G L) : len g⁻¹ = len g :=
  Nat.le_antisymm (len_inv_le g) (by simpa using len_inv_le g⁻¹)

theorem red_of_len (h : len (word u) = u.length) : Reduced u := by
  induction u with
  | nil => exact red_nil
  | cons x u ih =>
    have he := len_mul (gen x) (word u)
    rw [← word_cons,gen_len,h,List.length_cons] at he
    have h' := ih (Nat.le_antisymm (len_le u) (by omega))
    refine red_cons.mpr ⟨h',?_⟩
    intro hx
    obtain ⟨p,hp⟩ := hx.expose
    have e := (hp.cons x).eq.trans (Rel.pop x p).eq
    rw [e,List.length_cons,hp.len,List.length_cons] at h
    have := len_le p
    omega

theorem Reduced.back_red (h : Reduced u) : Reduced (back u) := by
  apply red_of_len
  rw [word_back,len_inv,length_back,h.length_eq]

section Lift
variable {H : Type} [Group H]

def value (f : L → H) : List L → H
  | [] => 1
  | a::u => f a * value f u

omit [Alphabet L] in
theorem value_append (f : L → H) (u v : List L) :
    value f (u++v) = value f u * value f v := by
  induction u <;> simp [value, *,mul_assoc]

structure Rules (f : L → H) : Prop where
  inv : ∀ a, f (bar a) = (f a)⁻¹
  swap : ∀ {a b}, independent a b → f a * f b = f b * f a

theorem Rel.value_eq (h : Rel u v) {f : L → H} (r : Rules f) : value f u = value f v := by
  induction h with
  | refl => rfl
  | cons x _ ih => simp only [value,ih]
  | swap e _ => simp only [value,← mul_assoc,r.swap e]
  | pop x w => simp [value,r.inv]
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

def lift (f : L → H) (r : Rules f) : G L →* H where
  toFun := Quotient.lift (value f) (fun _ _ h => Rel.value_eq h r)
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨u,rfl⟩ := exists_word g
    obtain ⟨v,rfl⟩ := exists_word h
    exact value_append f u v

theorem lift_word (f : L → H) (r : Rules f) (u : List L) : lift f r (word u) = value f u := rfl

@[simp] theorem lift_gen (f : L → H) (r : Rules f) (a : L) : lift f r (gen a) = f a :=
  mul_one _

theorem hom_ext {f g : G L →* H} (h : ∀ a, f (gen a) = g (gen a)) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨u,rfl⟩ := exists_word x
  induction u <;> simp [word_cons, *]

end Lift

end

end Trace
end OrientedLatticeShift

/-! Partial actions by reversible moves, and cyclic reduction at
states where the words in question can actually be performed. -/

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L X : Type} [Alphabet L] {a b : L} {u v w : List L} {x y z : X} {g h : G L}

structure Motion (L X : Type) [Alphabet L] where
  step : L → X → X → Prop
  rev : ∀ {a x y}, step a x y → step (bar a) y x
  det : ∀ {a x y z}, step a x y → step a x z → y = z
  square : ∀ {a b x y z}, independent a b → step a x y → step b y z →
    ∃ t, step b x t ∧ step a t z

variable {M : Motion L X}

def Run (M : Motion L X) : List L → X → X → Prop
  | [], x, y => x = y
  | a::u, x, y => ∃ z, M.step a x z ∧ Run M u z y

@[simp] theorem run_nil : Run M [] x y ↔ x = y := Iff.rfl

theorem run_cons : Run M (a::u) x y ↔ ∃ t, M.step a x t ∧ Run M u t y := Iff.rfl

@[simp] theorem run_one : Run M [a] x y ↔ M.step a x y := by simp [run_cons]

theorem run_append : Run M (u++v) x y ↔ ∃ t, Run M u x t ∧ Run M v t y := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append,run_cons,ih]
    constructor
    · rintro ⟨z,h,t,k,l⟩
      exact ⟨t,⟨z,h,k⟩,l⟩
    rintro ⟨t,⟨z,h,k⟩,l⟩
    exact ⟨z,h,t,k,l⟩

theorem Run.append (h : Run M u x y) (k : Run M v y z) : Run M (u++v) x z :=
  run_append.mpr ⟨y,h,k⟩

theorem Run.undo (h : Run M u x y) : Run M (back u) y x := by
  induction u generalizing x with
  | nil => exact (run_nil.mp h).symm
  | cons a u ih =>
    obtain ⟨t,e,f⟩ := run_cons.mp h
    rw [back_cons]
    exact (ih f).append (run_one.mpr (M.rev e))

theorem Run.det (h : Run M u x y) (k : Run M u x z) : y = z := by
  induction u generalizing x with
  | nil => exact (run_nil.mp h).symm.trans (run_nil.mp k)
  | cons a u ih =>
    obtain ⟨s,e,f⟩ := run_cons.mp h
    obtain ⟨t,l,p⟩ := run_cons.mp k
    cases M.det e l
    exact ih f p

theorem Run.shuffle (h : Run M u x y) (e : Shuffle u v) : Run M v x y := by
  induction e generalizing x with
  | nil => exact h
  | cons a _ ih =>
    obtain ⟨s,e,f⟩ := run_cons.mp h
    exact run_cons.mpr ⟨s,e,ih f⟩
  | swap e w =>
    obtain ⟨s,p,k⟩ := run_cons.mp h
    obtain ⟨t,q,l⟩ := run_cons.mp k
    obtain ⟨r,i,j⟩ := M.square e p q
    exact run_cons.mpr ⟨r,i,run_cons.mpr ⟨t,j,l⟩⟩
  | trans _ _ ih ik => exact ik (ih h)

theorem Run.shorten (h : Run M u x y) : Run M (normal u) x y := by
  induction u generalizing x with
  | nil => exact h
  | cons a u ih =>
    obtain ⟨s,p,k⟩ := run_cons.mp h
    rw [normal_cons]
    rcases push_cases a (normal u) with ⟨_,e⟩|e
    · rw [e]; exact run_cons.mpr ⟨s,p,ih k⟩
    obtain ⟨t,q,l⟩ := run_cons.mp ((ih k).shuffle e)
    cases M.det (M.rev p) q
    exact l

def Legal (M : Motion L X) (g : G L) (x y : X) : Prop := Run M (rep g) x y

theorem Run.legal (h : Run M u x y) : Legal M (word u) x y :=
  h.shorten.shuffle ((normal_red _).unique (rep_red _) ((rel_normal u).eq.symm.trans
    (word_rep _).symm))

theorem Legal.run (h : Legal M g x y) (e : word u = g) (r : Reduced u) : Run M u x y :=
  Run.shuffle h ((rep_red _).unique r ((word_rep _).trans e.symm))

theorem Legal.det (h : Legal M g x y) (k : Legal M g x z) : y = z := Run.det h k

@[simp] theorem legal_one : Legal M 1 x y ↔ x = y :=
  ⟨fun h => run_nil.mp (h.run rfl red_nil),fun h => (run_nil.mpr h).legal⟩

@[simp] theorem legal_gen : Legal M (gen a) x y ↔ M.step a x y :=
  ⟨fun h => run_one.mp (h.run rfl (by simp [red_cons,first_nil])),
   fun h => (run_one.mpr h).legal⟩

theorem Legal.mul (p : Legal M g x y) (q : Legal M h y z) : Legal M (g*h) x z := by
  simpa only [word_append,word_rep] using (Run.append p q).legal

theorem Legal.inv (p : Legal M g x y) : Legal M g⁻¹ y x := by
  simpa only [word_back,word_rep] using (Run.undo p).legal

theorem Legal.pow (p : Legal M g x x) (n : ℕ) : Legal M (g^n) x x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul p

/-- Plain concatenation powers, before imposing any group relations. -/
def copies {A : Type} (u : List A) : ℕ → List A
  | 0 => []
  | n+1 => u ++ copies u n

section
variable {A : Type} {p q : List A} {b : A}

@[simp] theorem copies_zero (p : List A) : copies p 0 = [] := rfl

theorem copies_succ (p : List A) (n : ℕ) : copies p (n+1) = p ++ copies p n := rfl

theorem copies_succ' (p : List A) (n : ℕ) : copies p (n+1) = copies p n ++ p := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies_succ _ (n+1),ih,← List.append_assoc,← copies_succ,ih]

@[simp] theorem copies_one (p : List A) : copies p 1 = p := by simp [copies_succ]

@[simp] theorem copies_len (p : List A) (n : ℕ) : (copies p n).length = p.length * n := by
  induction n <;> simp [copies, *,Nat.mul_succ,Nat.add_comm]

theorem copies_add (p : List A) (m n : ℕ) : copies p (m+n) = copies p m ++ copies p n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,copies_succ,ih,copies_succ,List.append_assoc]

theorem copies_mul (p : List A) (m n : ℕ) : copies p (m*n) = copies (copies p m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,copies_add,ih,copies_succ' _ n]

theorem mem_copies {n : ℕ} : b ∈ copies p n ↔ b ∈ p ∧ 0 < n := by
  induction n with
  | zero => simp
  | succ n ih => simp [copies_succ,ih]; tauto

theorem copies_reverse (p : List A) (n : ℕ) :
    (copies p n).reverse = copies p.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,List.reverse_append,ih,copies_succ' _ n]

theorem copies_append_swap (p q : List A) (n : ℕ) :
    copies (p++q) n ++ p = p ++ copies (q++p) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_succ,List.append_assoc,ih,copies_succ]
    simp [List.append_assoc]

end

@[simp] theorem word_copies (u : List L) (n : ℕ) : word (copies u n) = word u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,word_append,ih,pow_succ']

theorem First.block (h : First a u) : ¬Clear a u := fun e => Alphabet.irrefl _ (e a h.mem)

theorem Last.block (h : Last a u) : ¬Clear a u := fun e => Alphabet.irrefl _ (e a h.mem)

theorem First.in_block {n : ℕ} (h : First a (copies u n)) : First a u := by
  cases n with
  | zero => exact (first_nil _ h).elim
  | succ n =>
    rcases first_append.mp h with e|⟨e,l⟩
    · exact e
    exact (Alphabet.irrefl a (e _ (mem_copies.mp l.mem).1)).elim

theorem Last.in_block {n : ℕ} (h : Last a (copies u n)) : Last a u := by
  unfold Last at *
  rw [copies_reverse] at h
  exact h.in_block

def Cyclic (u : List L) : Prop := Reduced (u++u)

theorem Cyclic.red (h : Cyclic u) : Reduced u := Reduced.left h

theorem Cyclic.snoc (h : Cyclic u) {n : ℕ} : Reduced (copies u n) := by
  induction n with
  | zero => exact red_nil
  | succ n ih =>
    rw [copies_succ,reduced_join]
    exact ⟨h.red,ih,fun a ha he => (reduced_join.mp h).2.2 a ha he.in_block⟩

theorem Cyclic.len_pow (h : Cyclic u) (n : ℕ) : len (word u ^ n) = u.length * n := by
  rw [← word_copies,h.snoc.length_eq,copies_len]

theorem Cyclic.rev (h : Cyclic u) : Cyclic (back u) := by
  rw [Cyclic,← back_append]
  exact Reduced.back_red h

theorem expose_ends (f : First a u) (l : Last b u) (e : a ≠ b) :
    ∃ v, Shuffle u (a::(v++[b])) := by
  obtain ⟨p,hp⟩ := f.expose
  rcases last_cons.mp ((hp.last _).mp l) with k|⟨_,k⟩
  · obtain ⟨v,hv⟩ := k.expose
    exact ⟨v,hp.trans (hv.cons _)⟩
  exact (e k).elim

theorem cyclic_or_shorten (h : Reduced u) :
    Cyclic u ∨ ∃ a v, Shuffle u (a::(v++[bar a])) := by
  by_cases e : Cyclic u
  · exact .inl e
  right
  have bad : ¬ ∀ a, Last a u → ¬ First (bar a) u := fun he =>
    e (reduced_join.mpr ⟨h,h,he⟩)
  obtain ⟨a,ha⟩ := not_forall.mp bad
  obtain ⟨l,f⟩ := Classical.not_imp.mp ha
  obtain ⟨v,hv⟩ := expose_ends (Classical.byContradiction f) l (Alphabet.ne a)
  exact ⟨bar a,v,by rw [Alphabet.inv_inv]; exact hv⟩

/-- The base point in cyclic reduction can be reached by legal moves. -/
theorem Legal.cyclic_reduction {g : G L} {x y : X} (p : Legal M g x y) :
    ∃ (z : G L) (t : X) (u : List L), Legal M z x t ∧ Cyclic u ∧
      word u = z⁻¹ * g * z := by
  rcases cyclic_or_shorten (rep_red g) with h|⟨a,v,e⟩
  · exact ⟨1,x,rep g,by simp,h,by simp⟩
  obtain ⟨s,f,r⟩ := run_cons.mp (Run.shuffle p e)
  obtain ⟨t,hv,_⟩ := run_append.mp r
  have hs : len (word v) < len g := by
    have ee := e.len
    simp only [List.length_cons,List.length_append,List.length_nil] at ee
    change len (word v) < (rep g).length
    have := len_le v
    omega
  obtain ⟨z,b,w,hz,hw,he⟩ := hv.legal.cyclic_reduction
  refine ⟨gen a*z,b,w,(legal_gen.mpr f).mul hz,hw,?_⟩
  have eg : g = gen a * (word v * (gen a)⁻¹) := by
    rw [← word_rep g,e.eq,word_cons,word_append,← gen_bar]
    rfl
  rw [he,eg,mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel_left]
termination_by len g

theorem conjugate_pow (g h : G L) (n : ℕ) :
    (h⁻¹*g*h)^n = h⁻¹*g^n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    simp [mul_assoc]

theorem len_conjugate (g h : G L) : len (h⁻¹*g*h) ≤ 2*len h + len g := by
  have h₁ := len_mul (h⁻¹*g) h
  have h₂ := len_mul h⁻¹ g
  rw [len_inv] at h₂
  omega

theorem len_conjugate' (g h : G L) : len g ≤ 2*len h + len (h⁻¹*g*h) := by
  simpa [mul_assoc] using len_conjugate (h⁻¹*g*h) h⁻¹

/-- A quantitative form of stable length, avoiding limits. -/
def Speed (g : G L) (s : ℕ) := ∃ c : ℕ, ∀ n : ℕ,
  len (g^n) ≤ c + s*n ∧ s*n ≤ c + len (g^n)

theorem Cyclic.speed {vG : G L} (h : Cyclic u) (e : word u = vG⁻¹*g*vG) : Speed g u.length := by
  refine ⟨2*len vG,fun n => ?_⟩
  rw [← h.len_pow n,e,conjugate_pow]
  exact ⟨len_conjugate' _ _,len_conjugate _ _⟩

theorem Speed.pow {s : ℕ} (e : Speed g s) (q : ℕ) : Speed (g^q) (s*q) := by
  obtain ⟨c,h⟩ := e
  refine ⟨c,fun n => ?_⟩
  rw [← pow_mul,Nat.mul_assoc]
  exact h _

theorem Speed.inv {s : ℕ} (e : Speed g s) : Speed g⁻¹ s := by
  obtain ⟨c,h⟩ := e
  refine ⟨c,fun n => ?_⟩
  rw [inv_pow,len_inv]
  exact h n

theorem linear_bound {s t c : ℕ} (h : ∀ n : ℕ, s*n ≤ c + t*n) : s ≤ t := by
  by_contra hs
  have := Nat.mul_le_mul_right (c+1) (show t+1 ≤ s by omega)
  rw [Nat.add_mul,Nat.one_mul] at this
  have := h (c+1)
  omega

theorem Speed.upper {s t c : ℕ} (e : Speed g s)
    (hu : ∀ n : ℕ, len (g^n) ≤ c + t*n) : s ≤ t := by
  obtain ⟨b,h⟩ := e
  apply linear_bound (c := b+c)
  intro n
  exact Nat.le_trans (h n).2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (hu n) b)

theorem Speed.unique {s t : ℕ} (e : Speed g s) (f : Speed g t) : s = t := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := f
  exact Nat.le_antisymm (Speed.upper ⟨a,ha⟩ (fun n => (hb n).1))
    (Speed.upper ⟨b,hb⟩ (fun n => (ha n).1))

end

end Trace
end OrientedLatticeShift

/-! Traces that commute with a cyclically reduced word. Projection to
dependent sets converts the question into one about ordinary strings. -/

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L : Type} [Alphabet L] {a b : L} {u v w : List L} {g h : G L}

theorem keep_suffix (a : L) (r : Reduced (u++v))
    (h : ∀ b ∈ v, b ∈ u) :
    ∃ w, Reduced (w++v) ∧ word (w++v) = gen a * word (u++v) := by
  by_cases e : First (bar a) (u++v)
  · have f : First (bar a) u := by
      rcases first_append.mp e with k|⟨k,l⟩
      · exact k
      exact (Alphabet.irrefl _ (k _ (h _ l.mem))).elim
    obtain ⟨w,hw⟩ := f.expose
    have eq := hw.right v
    refine ⟨w,(red_cons.mp (eq.red.mp r)).1,?_⟩
    rw [eq.eq,List.cons_append,word_cons,gen_bar,mul_inv_cancel_left]
  exact ⟨a::u,red_cons.mpr ⟨r,e⟩,rfl⟩

theorem Cyclic.pad (h : Cyclic u) (v : List L) (m : ℕ) :
    ∃ w, Reduced (w ++ copies u m) ∧
      word (w ++ copies u m) = word v * word u ^ (v.length + m) := by
  induction v generalizing m with
  | nil => exact ⟨[],h.snoc,by simp⟩
  | cons a v ih =>
    obtain ⟨p,hp,ep⟩ := ih (m+1)
    rw [copies_succ,← List.append_assoc] at hp ep
    obtain ⟨w,hw,ew⟩ := keep_suffix a hp (fun _ hk =>
      List.mem_append.mpr (Or.inr (mem_copies.mp hk).1))
    refine ⟨w,hw,?_⟩
    rw [ew,ep,List.length_cons,word_cons,mul_assoc,show v.length+1+m = v.length+(m+1) by omega]

def TraceComm (u v : List L) : Prop := Shuffle (u++v) (v++u)

/-- After multiplication by a sufficiently large power, commutation
of group elements is already commutation without cancellation. -/
theorem Cyclic.promote (h : Cyclic u) (c : Commute (word u) g) :
    ∃ (k : ℕ) (v : List L), word v = g * word u ^ k ∧ Reduced v ∧
      (∀ a ∈ u, a ∈ v) ∧ TraceComm u v := by
  obtain ⟨w,r,e⟩ := h.pad (rep g) 1
  rw [copies_one] at r e
  rw [word_rep] at e
  have r' : Reduced ((w++u)++u) := by
    rw [reduced_join]
    refine ⟨r,h.red,?_⟩
    intro a ha hf
    rcases last_append.mp ha with l|⟨l,_⟩
    · exact (reduced_join.mp h).2.2 _ l hf
    exact hf.block (clear_bar.mpr l)
  have ec : word (u++(w++u)) = word ((w++u)++u) := by
    rw [word_append,word_append (w++u),e,← mul_assoc,c.eq,mul_assoc,
      ← pow_succ',mul_assoc,← pow_succ]
  have r'' : Reduced (u++(w++u)) := by
    apply red_of_len
    rw [ec,r'.length_eq,List.length_append,List.length_append (as := u),Nat.add_comm]
  exact ⟨_,w++u,e,r,fun _ ha => List.mem_append.mpr (.inr ha),r''.unique r' ec⟩

omit [Alphabet L] in
theorem common_root (p q : List L) (h : p++q = q++p) :
    ∃ (t : List L) (m n : ℕ), p = copies t m ∧ q = copies t n := by
  by_cases e : p = []
  · exact ⟨q,0,1,e,(copies_one q).symm⟩
  by_cases f : q = []
  · exact ⟨p,1,0,(copies_one p).symm,f⟩
  have hp := List.length_pos_iff.mpr e
  have hq := List.length_pos_iff.mpr f
  rcases List.append_eq_append_iff.mp h with ⟨r,hr,kr⟩|⟨r,hr,kr⟩
  · have hs := congrArg List.length hr
    rw [List.length_append] at hs
    obtain ⟨t,m,n,hm,hn⟩ := common_root p r (hr.symm.trans kr)
    exact ⟨t,m,m+n,hm,by rw [hr,hm,hn,copies_add]⟩
  have hs := congrArg List.length hr
  rw [List.length_append] at hs
  obtain ⟨t,m,n,hm,hn⟩ := common_root q r (hr.symm.trans kr)
  exact ⟨t,n+m,m,by rw [kr,hm,hn,copies_add],hm⟩
termination_by p.length + q.length
decreasing_by all_goals (simp_all only [List.length_append]; omega)

section Counts

omit [Alphabet L]

theorem read_copies (P : L → Prop) (w : List L) (m : ℕ) :
    read P (copies w m) = copies (read P w) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies_succ,read_append,ih,copies_succ]

def tally (a : L) (w : List L) := (read (· = a) w).length

@[simp] theorem tally_copies (a : L) (w : List L) (m : ℕ) :
    tally a (copies w m) = tally a w * m := by
  rw [tally,read_copies,copies_len]
  rfl

theorem tally_read {P : L → Prop} (h : P a) (w : List L) :
    tally a (read P w) = tally a w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hb : P b
    · by_cases ha : b = a <;> simp [tally,read_cons,hb,ha,h] at ih ⊢ <;> exact ih
    have ha : b ≠ a := fun e => hb (e ▸ h)
    simp [tally,read_cons,hb,ha] at ih ⊢
    exact ih

theorem tally_pos (hs : a ∈ u) : 0 < tally a u :=
  List.length_pos_of_mem (read_mem.mpr ⟨hs,rfl⟩ : a ∈ read (· = a) u)

theorem root_equal (he : u++v = v++u) (ha : a ∈ u) {m n : ℕ}
    (ht : tally a u * m = tally a v * n) : copies u m = copies v n := by
  obtain ⟨p,r,s,hp,hq⟩ := common_root u v he
  rw [hp] at ha
  rw [hp,hq,tally_copies,tally_copies,Nat.mul_assoc,Nat.mul_assoc] at ht
  rw [hp,hq,← copies_mul,← copies_mul,Nat.eq_of_mul_eq_mul_left
    (tally_pos (mem_copies.mp ha).1) ht]

end Counts

theorem TraceComm.read_comm (h : TraceComm u v) {P : L → Prop} (hp : Test P) :
    read P u ++ read P v = read P v ++ read P u := by
  simpa only [read_append] using Shuffle.read_eq h hp

theorem TraceComm.restrict (h : TraceComm u v) (ha : a ∈ u) (hb : b ∈ v)
    (e : ¬independent a b) : b ∈ u := by
  let P := fun x => x = a ∨ x = b
  obtain ⟨p,r,s,hp,hq⟩ := common_root _ _ (h.read_comm (pair_test e))
  have hua : a ∈ read P u := read_mem.mpr ⟨ha,.inl rfl⟩
  have hvb : b ∈ read P v := read_mem.mpr ⟨hb,.inr rfl⟩
  change read P u = _ at hp
  change read P v = _ at hq
  rw [hp] at hua
  rw [hq] at hvb
  have z : b ∈ read P u := hp.symm ▸ mem_copies.mpr
    ⟨(mem_copies.mp hvb).1,(mem_copies.mp hua).2⟩
  exact (read_mem.mp z).1

theorem TraceComm.projection (h : TraceComm u v) (ha : a ∈ u) {m n : ℕ}
    (ht : tally a u * m = tally a v * n) {P : L → Prop} (hp : Test P) (e : P a) :
    copies (read P u) m = copies (read P v) n :=
  root_equal (h.read_comm hp) (read_mem.mpr ⟨ha,e⟩) (by simpa only [tally_read e] using ht)

theorem TraceComm.propagate (h : TraceComm u v) (ha : a ∈ u) (e : ¬independent a b)
    {m n : ℕ} (ht : tally a u * m = tally a v * n) :
    tally b u * m = tally b v * n := by
  have E := congrArg (tally b) (h.projection ha ht (pair_test e) (.inl rfl))
  have hb : b = a ∨ b = b := .inr rfl
  simpa only [tally_copies,tally_read (P := fun x => x = a ∨ x = b) hb] using E

def Linked (u : List L) : Prop :=
  ∀ (P : L → Prop), (∀ a ∈ u, ∀ b ∈ u, ¬independent a b → P a → P b) →
    ∀ a ∈ u, P a → ∀ b ∈ u, P b

theorem TraceComm.commensurate (h : TraceComm u v) (hc : Linked u)
    (hs : ∀ a ∈ v, a ∈ u) (hu : 0 < u.length) :
    ∃ m n : ℕ, 0 < n ∧ word u ^ m = word v ^ n := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil u (List.length_pos_iff.mp hu)
  let m := tally a v
  let n := tally a u
  have hp : ∀ b ∈ u, tally b u * m = tally b v * n :=
    hc (fun b => tally b u * m = tally b v * n)
      (fun _ h₁ _ _ hn e => h.propagate h₁ hn e) a ha (Nat.mul_comm _ _)
  refine ⟨m,n,tally_pos ha,?_⟩
  rw [← word_copies,← word_copies]
  apply Shuffle.eq
  apply Agree.shuffle
  intro P ht
  rw [read_copies,read_copies]
  by_cases e : ∃ b ∈ u, P b
  · obtain ⟨b,hb,pb⟩ := e
    exact h.projection hb (hp b hb) ht pb
  have eu : read P u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact e ⟨b,read_mem.mp hb⟩
  have ev : read P v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact e ⟨b,hs b (read_mem.mp hb).1,(read_mem.mp hb).2⟩
  have ec (k : ℕ) : copies ([] : List L) k = [] :=
    List.length_eq_zero_iff.mp (by simp)
  rw [eu,ev,ec,ec]

theorem Speed.conj {s : ℕ} (hs : Speed g s) (z : G L) : Speed (z⁻¹*g*z) s := by
  obtain ⟨b,hb⟩ := hs
  refine ⟨2*len z + b,fun n => ?_⟩
  rw [conjugate_pow]
  obtain ⟨p,q⟩ := hb n
  have := len_conjugate (g^n) z
  have := len_conjugate' (g^n) z
  omega

theorem speed_pow_eq {s t n m : ℕ} (hs : Speed g s) (ht : Speed h t)
    (e : g^n = h^m) : s*n = t*m :=
  (hs.pow n).unique (e.symm ▸ ht.pow m)

theorem speed_pow_inv {s t n m : ℕ} (hs : Speed g s) (ht : Speed h t)
    (e : g^n = (h^m)⁻¹) : s*n = t*m :=
  (hs.pow n).unique (e.symm ▸ (ht.pow m).inv)

/-- One commensurable pair suffices. For two translations of the same
line the speed of the product is the sum or the absolute difference. -/
theorem line_speeds {s t z m k n : ℕ} (hs : Speed g s) (ht : Speed h t)
    (hz : Speed (g*h) z) (hc : Commute g h)
    (hn : 0 < n) (he : g^m = h^n * g^k) :
    z = s+t ∨ t = s+z ∨ s = z+t := by
  rcases Nat.le_total k m with le|le
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm,pow_add] at he
    have e : h^n = g^p := (mul_right_cancel he).symm
    have a := speed_pow_eq ht hs e
    have b := speed_pow_eq hz hs (show (g*h)^n = g^(n+p) by rw [hc.mul_pow,e,pow_add])
    rw [Nat.mul_add] at b
    left
    apply Nat.mul_right_cancel hn
    rw [Nat.add_mul,b,a]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,pow_add,← mul_assoc] at he
  have e : h^n = (g^p)⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_left
    exact mul_right_cancel (he.symm.trans (one_mul (g^m)).symm)
  have a := speed_pow_inv ht hs e
  rcases Nat.le_total n p with le|le
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    have b := speed_pow_inv hz hs (show (g*h)^n = (g^r)⁻¹ by
      rw [hc.mul_pow,e,Nat.add_comm,pow_add,mul_inv_rev,mul_inv_cancel_left])
    right; left
    apply Nat.mul_right_cancel hn
    rw [Nat.add_mul,a,b,Nat.mul_add]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have b := speed_pow_eq hz hs (show (g*h)^(p+r) = g^r by
    rw [hc.mul_pow,e,Nat.add_comm,pow_add,mul_inv_cancel_right])
  right; right
  apply Nat.mul_right_cancel hn
  rw [Nat.add_mul,a,b,Nat.mul_add,Nat.add_comm]

theorem speed_contradiction {s t z D m k n : ℕ} (hs : Speed g s) (ht : Speed h t)
    (hz : Speed (g*h) z) (hc : Commute g h)
    (hn : 0 < n) (he : g^m = (h * g^k)^n)
    (bs : D < s ∧ s ≤ 2*D) (bt : D < t ∧ t ≤ 2*D) (bz : D < z ∧ z ≤ 2*D) : False := by
  rw [(hc.symm.pow_right k).mul_pow,← pow_mul] at he
  have := line_speeds hs ht hz hc hn he
  omega

end

end Trace
end OrientedLatticeShift

/-! A reversible motion model for three distinguishable tokens on a graph.
A word records the edge used, but does not name the token that moves. -/

namespace OrientedLatticeShift
namespace Tokens

open Trace

noncomputable section

structure Network (V : Type) where
  adj : V → V → Prop
  rev : ∀ {a b}, adj a b → adj b a
  ne : ∀ {a b}, adj a b → a ≠ b

variable {V : Type} {E : Network V}

@[ext] structure Edge {V : Type} (E : Network V) where
  src : V
  dst : V
  link : E.adj src dst

def Edge.has (a : Edge E) (v : V) := v = a.src ∨ v = a.dst
def Edge.flip (a : Edge E) : Edge E := ⟨a.dst,a.src,E.rev a.link⟩

variable {a b : Edge E} {s : V}

theorem Edge.ne (a : Edge E) : a.src ≠ a.dst := E.ne a.link
theorem Edge.left (a : Edge E) : a.has a.src := .inl rfl
theorem Edge.right (a : Edge E) : a.has a.dst := .inr rfl

instance : Alphabet (Edge E) where
  bar := Edge.flip
  inv_inv _ := rfl
  ne a e := a.ne (congrArg Edge.dst e)
  independent a b := ∀ v, a.has v → ¬b.has v
  irrefl a h := h a.src a.left a.left
  symm h v e f := h v f e
  inv := by intros; simp [Edge.flip,Edge.has,or_comm]

@[simp] theorem bar_src (a : Edge E) : (bar a).src = a.dst := rfl
@[simp] theorem bar_dst (a : Edge E) : (bar a).dst = a.src := rfl
@[simp] theorem bar_has (a : Edge E) (v : V) : (bar a).has v ↔ a.has v := or_comm

theorem sep (h : independent a b) (e : a.has s) (f : b.has s) : False := h s e f

abbrev Frame (V : Type) := Fin 3 ↪ V

def prev (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1

theorem prev_inj : Function.Injective prev :=
  show ∀ i j, prev i = prev j → i = j by decide

theorem prev_ne (i : Fin 3) : prev i ≠ i := by fin_cases i <;> decide

theorem prev_three (i : Fin 3) : prev (prev (prev i)) = i := by fin_cases i <;> decide

def turn (x : Frame V) : Frame V := ⟨fun i => x (prev i),x.injective.comp prev_inj⟩

@[simp] theorem turn_apply (x : Frame V) (i : Fin 3) : turn x i = x (prev i) := rfl

variable {x y z : Frame V} {i j : Fin 3}

def Step (a : Edge E) (x y : Frame V) : Prop :=
  ∃ i, x i = a.src ∧ y i = a.dst ∧ ∀ j, j ≠ i → y j = x j

theorem Step.rev (h : Step a x y) : Step (bar a) y x := by
  obtain ⟨i,p,q,r⟩ := h
  exact ⟨i,q,p,fun t e => (r t e).symm⟩

theorem Step.det (h : Step a x y) (k : Step a x z) : y = z := by
  obtain ⟨i,p,q,r⟩ := h
  obtain ⟨j,l,m,n⟩ := k
  have e := x.injective (p.trans l.symm)
  subst j
  ext t
  by_cases ht : t = i
  · subst t; exact q.trans m.symm
  exact (r t ht).trans (n t ht).symm

theorem Step.vacant (h : Step a x y) (i : Fin 3) : x i ≠ a.dst := by
  obtain ⟨j,p,q,r⟩ := h
  intro e
  by_cases l : i = j
  · subst j; exact a.ne (p.symm.trans e)
  exact l (y.injective ((r i l).trans (e.trans q.symm)))

theorem Step.rotate (h : Step a x y) : Step a (turn x) (turn y) := by
  obtain ⟨i,p,q,r⟩ := h
  refine ⟨prev (prev i),by simp [prev_three,p],by simp [prev_three,q],?_⟩
  intro j e
  exact r _ (fun k => e (prev_inj (k.trans (prev_three _).symm)))

theorem step_square (e : independent a b) (h : Step a x y) (k : Step b y z) :
    ∃ t, Step b x t ∧ Step a t z := by
  have hv := k.vacant
  obtain ⟨i,p,q,r⟩ := h
  obtain ⟨j,l,m,n⟩ := k
  have hij : i ≠ j := by
    rintro rfl
    exact sep e a.right (.inl (q.symm.trans l))
  have vb (d : Fin 3) : x d ≠ b.dst := by
    by_cases hd : d = i
    · subst d
      rw [p]
      exact fun h => sep e a.left (.inr h)
    rw [← r d hd]; exact hv d
  let t : Frame V := ⟨fun d => if d = j then b.dst else x d,by
    intro d f
    dsimp
    split_ifs with hd hf hf
    · exact fun _ => hd.trans hf.symm
    · exact fun h => (vb f h.symm).elim
    · exact fun h => (vb d h).elim
    exact fun h => x.injective h⟩
  have et (d : Fin 3) : t d = if d = j then b.dst else x d := rfl
  refine ⟨t,⟨j,(r j hij.symm).symm.trans l,by simp [et],?_⟩,
    i,by simp [et,hij,p],(n i hij).trans q,?_⟩
  · intro d hd; simp [et,hd]
  intro d hd
  by_cases hf : d = j
  · subst d; simp [et,m]
  simp [et,hf,n d hf,r d hd]

def tokens (E : Network V) : Motion (Edge E) (Frame V) where
  step := Step
  rev := Step.rev
  det := Step.det
  square := step_square

variable {u v : List (Edge E)} {g h : G (Edge E)}

theorem rotate_run (p : Run (tokens E) u x y) : Run (tokens E) u (turn x) (turn y) := by
  induction u generalizing x with
  | nil => exact congrArg turn (run_nil.mp p)
  | cons a u ih =>
    obtain ⟨s,h,k⟩ := run_cons.mp p
    exact run_cons.mpr ⟨turn s,Step.rotate h,ih k⟩

theorem rotate_legal (p : Legal (tokens E) g x y) :
    Legal (tokens E) g (turn x) (turn y) := rotate_run p

theorem turn_pow (p : Legal (tokens E) g x (turn x)) (n : ℕ) :
    ∃ y, Legal (tokens E) (g^n) x y := by
  induction n with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨s,e⟩ := ih
    exact ⟨turn s,by rw [pow_succ']; exact p.mul (rotate_legal e)⟩

theorem run_const (p : Run (tokens E) u x y) {P : V → Prop}
    (he : ∀ a ∈ u, P a.src ↔ P a.dst) (i : Fin 3) : P (x i) ↔ P (y i) := by
  induction u generalizing x with
  | nil => rw [run_nil.mp p]
  | cons a u ih =>
    obtain ⟨s,k,q⟩ := run_cons.mp p
    have e := ih q (fun a ha => he a (List.mem_cons_of_mem _ ha))
    rw [← e]
    obtain ⟨j,l,m,n⟩ := (show Step _ _ _ from k)
    by_cases h : i = j
    · subst i; rw [l,m]; exact he _ (by simp)
    rw [n _ h]

theorem run_uses (p : Run (tokens E) u x y) {P : V → Prop}
    (hi : ∀ i, P (x i)) (he : ∀ a ∈ u, P a.src → P a.dst) :
    ∀ a ∈ u, P a.src := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
    obtain ⟨s,k,q⟩ := run_cons.mp p
    obtain ⟨j,l,m,n⟩ := (show Step _ _ _ from k)
    have h : P a.src := l ▸ hi j
    have hs (i : Fin 3) : P (s i) := by
      by_cases e : i = j
      · subst i; rw [m]; exact he _ (by simp) h
      rw [n i e]; exact hi i
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · exact h
    exact ih q hs (fun b e => he _ (List.mem_cons_of_mem _ e)) b h'

theorem run_fixed (p : Run (tokens E) u x y) (i : Fin 3)
    (avoid : ∀ a ∈ u, x i ≠ a.src) : x i = y i := by
  induction u generalizing x with
  | nil => rw [run_nil.mp p]
  | cons a u ih =>
    obtain ⟨s,k,q⟩ := run_cons.mp p
    obtain ⟨j,l,_,n⟩ := (show Step _ _ _ from k)
    have e : i ≠ j := by rintro rfl; exact avoid a (by simp) l
    rw [← n i e]
    exact ih q (fun b hb => by rw [n i e]; exact avoid _ (List.mem_cons_of_mem _ hb))

theorem covers (p : Run (tokens E) u x (turn x)) (i : Fin 3) :
    ∃ a ∈ u, x i = a.src := by
  by_contra h
  have k : x i = x (prev i) := run_fixed p i (fun a ha he => h ⟨a,ha,he⟩)
  exact prev_ne i (x.injective k.symm)

theorem turn_transitive {P : Fin 3 → Prop} (h : ∀ i, P i ↔ P (prev i))
    (i j : Fin 3) : P i ↔ P j := by
  have h₁ : P 1 ↔ P 0 := h 1
  have h₂ : P 2 ↔ P 1 := h 2
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] <;> tauto

theorem linked (p : Run (tokens E) u x (turn x)) : Linked u := by
  intro P hp a ha h
  let Q (s : V) := ∃ b ∈ u, b.has s ∧ P b
  have edge (b : Edge E) (hb : b ∈ u) {s : V} (hs : b.has s) : Q s ↔ P b := by
    constructor
    · rintro ⟨c,hc,l,k⟩
      exact hp c hc b hb (fun e => sep e l hs) k
    exact fun e => ⟨b,hb,hs,e⟩
  have eq (b : Edge E) (hb : b ∈ u) : Q b.src ↔ Q b.dst :=
    (edge b hb b.left).trans (edge b hb b.right).symm
  have init (i : Fin 3) : Q (x i) := by
    by_contra hn
    have hi (j : Fin 3) : ¬ Q (x j) :=
      mt (turn_transitive (P := fun k => Q (x k)) (run_const p eq) j i).mp hn
    have hm := run_uses p (P := fun s => ¬ Q s) hi (fun b hb => mt (eq b hb).mpr)
    exact hm a ha ((edge a ha a.left).mpr h)
  intro b hb
  exact (edge b hb b.left).mp (run_uses p init (fun c hc => (eq c hc).mp) b hb)

theorem dependent_only (p : Run (tokens E) u x (turn x))
    (q : Run (tokens E) v x y) (h : TraceComm u v) : ∀ a ∈ v, a ∈ u := by
  let P (s : V) := ∃ b ∈ u, b.has s
  have hi (i : Fin 3) : P (x i) := by
    obtain ⟨b,hb,e⟩ := covers p i
    exact ⟨b,hb,.inl e⟩
  have cl (a : Edge E) (ha : a ∈ v) (he : P a.src) : a ∈ u := by
    obtain ⟨b,hb,e⟩ := he
    exact h.restrict hb ha (fun l => sep l e a.left)
  intro a ha
  exact cl a ha (run_uses q hi (fun b hb l => ⟨b,cl b hb l,b.right⟩) a ha)

/-- The short loop to be extracted from the continuous coloring. -/
def Short (E : Network V) (D : ℕ) :=
  ∃ (x : Frame V) (u : List (Edge E)), Run (tokens E) u x (turn x) ∧ u.length ≤ D

/-- It is enough to control the lengths on an arithmetic progression. -/
def Bound (g : G (Edge E)) (D : ℕ) :=
  ∃ N c : ℕ, 0 < N ∧ ∀ n : ℕ, len (g^(N*n)) ≤ c + (2*D*N)*n

theorem get_speed {D : ℕ} (no : ¬Short E D) (q : Legal (tokens E) g x (turn x))
    (bound : Bound g D) : ∃ s, Speed g s ∧ D < s ∧ s ≤ 2*D := by
  obtain ⟨z,y,u,hy,hu,he⟩ := q.cyclic_reduction
  have hs := hu.speed he
  refine ⟨u.length,hs,?_,?_⟩
  · have p : Legal (tokens E) (word u) y (turn y) := by
      rw [he]; exact (hy.inv.mul q).mul (rotate_legal hy)
    exact Nat.lt_of_not_ge (fun hl => no ⟨y,u,p.run rfl hu.red,hl⟩)
  obtain ⟨N,c,hN,hc⟩ := bound
  apply (Nat.mul_le_mul_right_iff hN).mp
  exact (hs.pow N).upper (c := c) (fun n => by rw [← pow_mul]; exact hc n)

theorem turn_ne (x : Frame V) : x ≠ turn x := by
  intro e
  have h : x 0 = x (prev 0) := congrArg (fun z : Frame V => z 0) e
  exact prev_ne _ (x.injective h.symm)

theorem turn_nonempty (p : Run (tokens E) u x (turn x)) : 0 < u.length :=
  List.length_pos_iff.mpr (by rintro rfl; exact turn_ne _ (run_nil.mp p))

theorem commute_turns (p : Run (tokens E) u x (turn x)) (hu : Cyclic u)
    (q : Legal (tokens E) g x (turn x)) (c : Commute (word u) g) :
    ∃ m k n : ℕ, 0 < n ∧ word u ^ m = (g * word u ^ k)^n := by
  obtain ⟨k,v,e,r,_,h⟩ := hu.promote c
  obtain ⟨s,hs⟩ := turn_pow p.legal k
  have hv := (q.mul (rotate_legal hs)).run e r
  obtain ⟨m,n,hn,he⟩ := h.commensurate (linked p) (dependent_only p hv h) (turn_nonempty p)
  rw [e] at he
  exact ⟨m,k,n,hn,he⟩

theorem conjugate_comm {K : Type} [Group K] {g h : K} (c : Commute g h) (z : K) :
    Commute (z⁻¹*g*z) (z⁻¹*h*z) := by
  show _ * _ = _ * _
  simp only [mul_assoc,mul_inv_cancel_left]
  rw [← mul_assoc g h,c.eq,mul_assoc]

/-- Three commuting legal motions of a triple with product one and
speed at most twice the cutoff force a short cyclic permutation. -/
theorem short_of_three {D : ℕ} {k : G (Edge E)}
    (p : Legal (tokens E) g x (turn x)) (q : Legal (tokens E) h x (turn x))
    (r : Legal (tokens E) k x (turn x)) (c : Commute g h) (he : g*h*k = 1)
    (bg : Bound g D) (bh : Bound h D) (bk : Bound k D) : Short E D := by
  by_contra no
  obtain ⟨s,hs,bs⟩ := get_speed no p bg
  obtain ⟨t,ht,bt⟩ := get_speed no q bh
  obtain ⟨l,hl,bl⟩ := get_speed no r bk
  have hz : Speed (g*h) l := by rw [← inv_eq_of_mul_eq_one_left he]; exact hl.inv
  obtain ⟨z,y,u,hy,hu,eu⟩ := p.cyclic_reduction
  have ep : Legal (tokens E) (word u) y (turn y) := by
    rw [eu]; exact (hy.inv.mul p).mul (rotate_legal hy)
  have eq := (hy.inv.mul q).mul (rotate_legal hy)
  have ec := conjugate_comm c z
  rw [← eu] at ec
  obtain ⟨m,j,n,hn,em⟩ := commute_turns (ep.run rfl hu.red) hu eq ec
  rw [eu] at ec em
  have sz : Speed (z⁻¹*g*z * (z⁻¹*h*z)) l := by
    simpa only [mul_assoc,mul_inv_cancel_left] using hz.conj z
  exact speed_contradiction (hs.conj z) (ht.conj z) sz ec hn em bs bt bl

theorem no_two : ¬ Short E 2 := by
  rintro ⟨x,u,h,e⟩
  obtain ⟨a,ha,ea⟩ := covers h 0
  obtain ⟨b,hb,eb⟩ := covers h 1
  obtain ⟨c,hc,ec⟩ := covers h 2
  have ab : a ≠ b := by
    rintro rfl; exact (by decide : (0 : Fin 3) ≠ 1) (x.injective (ea.trans eb.symm))
  have ac : a ≠ c := by
    rintro rfl; exact (by decide : (0 : Fin 3) ≠ 2) (x.injective (ea.trans ec.symm))
  have bc : b ≠ c := by
    rintro rfl; exact (by decide : (1 : Fin 3) ≠ 2) (x.injective (eb.trans ec.symm))
  cases u with
  | nil => contradiction
  | cons l u =>
    cases u with
    | nil => simp at ha hb; exact ab (ha.trans hb.symm)
    | cons m u =>
      have hu : u = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at e; omega)
      subst u
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
        contradiction

end

end Tokens
end OrientedLatticeShift

/-! Seven moves on a graph of girth at least eight. A height certificate
checks the radius-three tree around each vertex. First follow each token
in turn to form a closed walk. Its small support leaves one vacancy. -/

namespace OrientedLatticeShift
namespace Tokens

open Trace

noncomputable section

variable {V : Type} {E : Network V} {a b : Edge E} {u v w : List (Edge E)}
  {x y z : Frame V} {r s t : V}

/-- A vertex either has height at least four, or it has no horizontal
neighbor and at most one descending neighbor. -/
structure Height (E : Network V) (r : V) (d : V → ℕ) : Prop where
  base : d r = 0
  lip : ∀ a : Edge E, d a.dst ≤ d a.src + 1
  change : ∀ a : Edge E, d a.src ≤ 3 → d a.src ≠ d a.dst
  down : ∀ a b : Edge E, a.src = b.src → d a.src ≤ 3 →
    d a.dst < d a.src → d b.dst < d b.src → a = b

def Sparse (E : Network V) : Prop := ∀ r, ∃ d, Height E r d

def Walk : List (Edge E) → V → V → Prop
  | [], r, s => r = s
  | a::u, r, s => r = a.src ∧ Walk u a.dst s

def Reversal (u : List (Edge E)) := ∃ p a q, u = p ++ a::bar a::q

@[simp] theorem walk_nil : Walk ([] : List (Edge E)) r s ↔ r = s := Iff.rfl

theorem walk_cons : Walk (a::u) r s ↔ r = a.src ∧ Walk u a.dst s := Iff.rfl

theorem Walk.append (h : Walk u r s) (k : Walk v s t) : Walk (u++v) r t := by
  induction u generalizing r with
  | nil => exact (walk_nil.mp h).symm ▸ k
  | cons a u ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    exact walk_cons.mpr ⟨e,ih l⟩

theorem Walk.split (h : Walk (u++v) r s) : ∃ t, Walk u r t ∧ Walk v t s := by
  induction u generalizing r with
  | nil => exact ⟨r,rfl,h⟩
  | cons a u ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    obtain ⟨t,ht,k⟩ := ih l
    exact ⟨t,walk_cons.mpr ⟨e,ht⟩,k⟩

theorem Walk.bound {d : V → ℕ} (hd : Height E r d) (h : Walk u s r) :
    d s ≤ u.length := by
  induction u generalizing s with
  | nil => rw [walk_nil.mp h,hd.base]; exact Nat.zero_le _
  | cons a u ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    have k := hd.lip (bar a)
    rw [bar_src,bar_dst] at k
    rw [e,List.length_cons]
    have := ih l
    omega

theorem Reversal.cons (a : Edge E) (h : Reversal u) : Reversal (a::u) := by
  obtain ⟨p,b,q,rfl⟩ := h
  exact ⟨a::p,b,q,rfl⟩

theorem Height.climb {d : V → ℕ} (hd : Height E r d) (h : Walk u a.dst r)
    (e : d a.src < d a.dst) (size : d a.dst + u.length ≤ 7) :
    Reversal (a::u) := by
  induction u generalizing a with
  | nil => rw [walk_nil.mp h,hd.base] at e; omega
  | cons b u ih =>
    have l := h.bound hd
    have k : d a.dst ≤ 3 := by omega
    obtain ⟨eq,hb⟩ := walk_cons.mp h
    have ch := hd.change b (eq ▸ k)
    by_cases he : d b.src < d b.dst
    · apply Reversal.cons
      apply ih hb he
      have := hd.lip b
      rw [eq,List.length_cons] at size
      omega
    have eb : b = bar a := hd.down b (bar a) eq.symm (eq ▸ k) (by omega) e
    subst b
    exact ⟨[],a,u,rfl⟩

theorem Sparse.reversal (ht : Sparse E) (h : Walk u r r)
    (hn : u ≠ []) (le : u.length ≤ 7) : Reversal u := by
  obtain ⟨d,hd⟩ := ht r
  cases u with
  | nil => contradiction
  | cons a u =>
    obtain ⟨e,k⟩ := walk_cons.mp h
    have z : d a.src = 0 := e ▸ hd.base
    have l := hd.change a (by omega)
    have := hd.lip a
    rw [List.length_cons] at le
    exact hd.climb k (by omega) (by omega)

theorem Reversal.not_reduced (h : Reversal u) : ¬ Reduced u := by
  obtain ⟨p,a,q,rfl⟩ := h
  intro e
  exact (red_cons.mp e.right).2 (first_cons_self _ _)

def Within (S : Finset V) (u : List (Edge E)) : Prop :=
  ∀ a ∈ u, a.src ∈ S ∧ a.dst ∈ S

theorem Walk.ending {S : Finset V} (h : Walk u r s) (e : r ∈ S) (l : Within S u) :
    s ∈ S := by
  induction u generalizing r with
  | nil => rw [← walk_nil.mp h]; exact e
  | cons a u ih =>
    exact ih (walk_cons.mp h).2 (l a (by simp)).2
      (fun b hb => l b (List.mem_cons_of_mem _ hb))

/-- Erasing an immediate reversal loses at most one vertex. -/
theorem Sparse.small (ht : Sparse E) {u : List (Edge E)} (h : Walk u r r)
    (le : u.length ≤ 7) : ∃ S : Finset V, r ∈ S ∧ Within S u ∧ 2*S.card ≤ u.length+2 := by
  classical
  by_cases hn : u = []
  · subst u
    exact ⟨{r},by simp,by simp [Within],by simp⟩
  obtain ⟨p,a,q,hu⟩ := ht.reversal h hn le
  subst u
  obtain ⟨s,hp,hs⟩ := h.split
  obtain ⟨e,hb⟩ := walk_cons.mp hs
  have hq : Walk q s r := by rw [e]; exact (walk_cons.mp hb).2
  simp only [List.length_append,List.length_cons] at le
  have hm : (p++q).length ≤ 7 := by rw [List.length_append]; omega
  obtain ⟨S,hr,k,hs⟩ := ht.small (hp.append hq) hm
  have ha : a.src ∈ S := e ▸ hp.ending hr (fun b hb => k b (List.mem_append.mpr (.inl hb)))
  refine ⟨insert a.dst S,Finset.mem_insert_of_mem hr,?_,?_⟩
  · intro b hb
    have transfer (l : b ∈ p ++ q) : b.src ∈ insert a.dst S ∧ b.dst ∈ insert a.dst S :=
      ⟨Finset.mem_insert_of_mem (k _ l).1,Finset.mem_insert_of_mem (k _ l).2⟩
    simp only [List.mem_append,List.mem_cons] at hb
    rcases hb with he|rfl|rfl|he
    · exact transfer (List.mem_append.mpr (.inl he))
    · simp [ha]
    · simp [ha]
    exact transfer (List.mem_append.mpr (.inr he))
  have := Finset.card_insert_le a.dst S
  rw [List.length_append] at hs
  simp only [List.length_append,List.length_cons]
  omega
termination_by u.length
decreasing_by subst u; simp only [List.length_append,List.length_cons]; omega

theorem tracks (h : Run (tokens E) u x y) :
    ∃ p q w, Walk p (x 0) (y 0) ∧ Walk q (x 2) (y 2) ∧ Walk w (x 1) (y 1) ∧
      (∀ a ∈ u, a ∈ p++q++w) ∧ (p++q++w).length = u.length := by
  induction u generalizing x with
  | nil =>
    cases run_nil.mp h
    exact ⟨[],[],[],by simp⟩
  | cons a u ih =>
    obtain ⟨s,k,h'⟩ := run_cons.mp h
    obtain ⟨p,q,w,hp,hq,hw,hm,hl⟩ := ih h'
    obtain ⟨i,l,m,n⟩ := (show Step _ _ _ from k)
    simp only [List.mem_append] at hm
    simp only [List.length_append] at hl
    fin_cases i
    · refine ⟨a::p,q,w,walk_cons.mpr ⟨l,by rw [← m]; exact hp⟩,
        by rw [← n 2 (by decide)]; exact hq,by rw [← n 1 (by decide)]; exact hw,?_,?_⟩
      · intro b hb
        simp only [List.mem_cons,List.mem_append] at hb ⊢
        rcases hb with rfl|hb
        · tauto
        have := hm b hb
        tauto
      simp only [List.length_append,List.length_cons]; omega
    · refine ⟨p,q,a::w,by rw [← n 0 (by decide)]; exact hp,by rw [← n 2 (by decide)]; exact hq,
        walk_cons.mpr ⟨l,by rw [← m]; exact hw⟩,?_,?_⟩
      · intro b hb
        simp only [List.mem_cons,List.mem_append] at hb ⊢
        rcases hb with rfl|hb
        · tauto
        have := hm b hb
        tauto
      simp only [List.length_append,List.length_cons]; omega
    refine ⟨p,a::q,w,by rw [← n 0 (by decide)]; exact hp,
      walk_cons.mpr ⟨l,by rw [← m]; exact hq⟩,by rw [← n 1 (by decide)]; exact hw,?_,?_⟩
    · intro b hb
      simp only [List.mem_cons,List.mem_append] at hb ⊢
      rcases hb with rfl|hb
      · tauto
      have := hm b hb
      tauto
    simp only [List.length_append,List.length_cons]; omega

theorem sparse_support (ht : Sparse E) (p : Run (tokens E) u x (turn x)) (le : u.length ≤ 7) :
    ∃ S : Finset V, Within S u ∧ S.card ≤ 4 := by
  obtain ⟨w,q,v,hw,hq,hv,e,l⟩ := tracks p
  have h : Walk (w++q++v) (x 0) (x 0) := (hw.append hq).append hv
  obtain ⟨S,_,k,hs⟩ := ht.small h (by rwa [l])
  exact ⟨S,fun a ha => k a (e a ha),by omega⟩

def Vacant (S : Finset V) (x : Frame V) (r : V) : Prop :=
  (∀ i, x i ∈ S) ∧ r ∈ S ∧ ∀ i, x i ≠ r

theorem Vacant.unique {S : Finset V} (hr : Vacant S x r) (hs : Vacant S x s)
    (size : S.card ≤ 4) : r = s := by
  classical
  by_contra h
  let T := (Finset.univ : Finset (Fin 3)).map x
  have card : T.card = 3 := by simp [T]
  have nr : r ∉ T := by simpa [T] using hr.2.2
  have ns : s ∉ insert r T := by simpa [T,Ne.symm h] using hs.2.2
  have sub : insert s (insert r T) ⊆ S := by
    intro t he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hs.2.1
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hr.2.1
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact hr.1 i
  have p := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem ns,Finset.card_insert_of_notMem nr,card] at p
  omega

theorem vacancy_walk {S : Finset V} (h : Run (tokens E) u x y) (le : S.card ≤ 4)
    (within : Within S u) (hx : Vacant S x r) (hy : Vacant S y s) : Walk u.reverse s r := by
  induction u generalizing x r with
  | nil =>
    cases run_nil.mp h
    exact hy.unique hx le
  | cons a u ih =>
    obtain ⟨z,k,p⟩ := run_cons.mp h
    change Step _ _ _ at k
    obtain ⟨l,m⟩ := within a (by simp)
    have e := hx.unique ⟨hx.1,m,k.vacant⟩ le
    have hz : Vacant S z a.src := by
      refine ⟨?_,l,k.rev.vacant⟩
      obtain ⟨i,_,d,g⟩ := k
      intro j
      by_cases eq : j = i
      · rw [eq,d]; exact m
      rw [g _ eq]; exact hx.1 j
    rw [List.reverse_cons]
    exact (ih p (fun b hb => within _ (List.mem_cons_of_mem _ hb)) hz).append
      (walk_cons.mpr ⟨rfl,e.symm⟩)

theorem Sparse.no_seven (ht : Sparse E) : ¬ Short E 7 := by
  rintro ⟨x,v,h,hl⟩
  have le := Nat.le_trans (normal_short v) hl
  have p := h.shorten
  have red := normal_red v
  generalize normal v = u at p le red
  obtain ⟨S,k,size⟩ := sparse_support ht p le
  have hi (i : Fin 3) : x i ∈ S := by
    obtain ⟨a,ha,e⟩ := covers p i
    rw [e]; exact (k _ ha).1
  have hn : u ≠ [] := List.length_pos_iff.mp (turn_nonempty p)
  have ex : ∃ r, Vacant S x r := by
    cases u with
    | nil => contradiction
    | cons a u =>
      obtain ⟨_,he,_⟩ := run_cons.mp p
      exact ⟨a.dst,hi,(k _ (by simp)).2,Step.vacant he⟩
  obtain ⟨r,hr⟩ := ex
  have hy : Vacant S (turn x) r :=
    ⟨fun i => hi (prev i),hr.2.1,fun i => hr.2.2 (prev i)⟩
  have w := vacancy_walk p size k hr hy
  exact (ht.reversal w (by simpa using hn) (by simpa using le)).not_reduced red.reverse

end

end Tokens
end OrientedLatticeShift

/-! Rotation and legal conjugation. If a twisted motion becomes trivial
after one period, its word part can be killed by changing the base state. -/

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L K X : Type} [Alphabet L] [Alphabet K] {a b : L} {u v : List L}
  {g h : G L} {x y : X}

structure Relabel (L K : Type) [Alphabet L] [Alphabet K] where
  f : L → K
  inv : ∀ a, f (bar a) = bar (f a)
  ind : ∀ {a b}, independent a b → independent (f a) (f b)

def Relabel.hom (T : Relabel L K) : G L →* G K :=
  lift (fun a => gen (T.f a)) ⟨by intro a; rw [T.inv,gen_bar],fun h => gen_swap (T.ind h)⟩

@[simp] theorem Relabel.gen_hom (T : Relabel L K) (a : L) : T.hom (gen a) = gen (T.f a) :=
  lift_gen _ _ _

theorem Relabel.map_word (T : Relabel L K) (u : List L) :
    T.hom (word u) = word (u.map T.f) := by
  induction u <;> simp [word_cons, *]

theorem Relabel.short (T : Relabel L K) (g : G L) : len (T.hom g) ≤ len g := by
  have h := len_le ((rep g).map T.f)
  rw [← T.map_word,word_rep,List.length_map] at h
  exact h

structure Rotation (L : Type) [Alphabet L] extends Relabel L L where
  inj : Function.Injective f
  reflect : ∀ {a b}, independent (f a) (f b) → independent a b

namespace Rotation
variable (T : Rotation L)

theorem map_first {s : L} (h : First s (u.map T.f)) :
    ∃ a, First a u ∧ T.f a = s := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons a u ih =>
    rw [List.map_cons,first_cons] at h
    rcases h with h|⟨h,e⟩
    · exact ⟨a,first_cons_self _ _,h⟩
    obtain ⟨b,hb,rfl⟩ := ih e
    exact ⟨b,first_cons.mpr (.inr ⟨T.reflect h,hb⟩),rfl⟩

theorem first_map (h : First a u) : First (T.f a) (u.map T.f) := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons b u ih =>
    rw [List.map_cons,first_cons]
    rcases first_cons.mp h with e|⟨k,l⟩
    · exact .inl (congrArg _ e)
    exact .inr ⟨T.ind k,ih l⟩

theorem map_red (h : Reduced u) : Reduced (u.map T.f) := by
  induction u with
  | nil => exact red_nil
  | cons a u ih =>
    obtain ⟨hu,f⟩ := red_cons.mp h
    refine red_cons.mpr ⟨ih hu,?_⟩
    rw [← T.inv]
    intro e
    obtain ⟨b,hb,k⟩ := T.map_first e
    exact f (T.inj k ▸ hb)

theorem length_eq (g : G L) : len (T.hom g) = len g := by
  have h := (T.map_red (rep_red g)).length_eq
  rw [← T.map_word,word_rep,List.length_map] at h
  exact h

variable {M : Motion L X}

def Covers (M : Motion L X) (R : X → X) : Prop :=
  ∀ {a x y}, M.step a x y → M.step (T.f a) (R x) (R y)

theorem run {R : X → X} (e : T.Covers M R) (h : Run M u x y) :
    Run M (u.map T.f) (R x) (R y) := by
  induction u generalizing x with
  | nil => exact congrArg R (run_nil.mp h)
  | cons a u ih =>
    obtain ⟨z,k,l⟩ := run_cons.mp h
    exact run_cons.mpr ⟨R z,e k,ih l⟩

theorem legal {R : X → X} (e : T.Covers M R) (h : Legal M g x y) :
    Legal M (T.hom g) (R x) (R y) := by
  simpa only [← T.map_word,word_rep] using (T.run e (show Run M (rep g) x y from h)).legal
end Rotation

/-- Repeated multiplication with the second factor rotated. -/
def twisted {H : Type} [Group H] (f : H →* H) (g : H) : ℕ → H
  | 0 => 1
  | n+1 => g * f (twisted f g n)

theorem twisted_conj {H : Type} [Group H] (f : H →* H) (g z : H) (n : ℕ) :
    twisted f (z⁻¹*g*f z) n = z⁻¹*twisted f g n*f^[n] z := by
  induction n with
  | zero => simp [twisted]
  | succ n ih =>
    rw [twisted,twisted,ih,map_mul,map_mul,map_inv,Function.iterate_succ_apply']
    simp [mul_assoc]

def tower (T : Rotation L) (u : List L) : ℕ → List L
  | 0 => []
  | n+1 => u ++ (tower T u n).map T.f

theorem word_tower (T : Rotation L) (u : List L) (n : ℕ) :
    word (tower T u n) = twisted T.hom (word u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,word_append,← T.map_word,ih,twisted]

inductive Raise (T : Rotation L) (u : List L) (a : L) : L → Prop
  | start : Raise T u a a
  | next {b : L} (h : Raise T u a b) (e : Clear (T.f b) u) : Raise T u a (T.f b)

variable {T : Rotation L} {M : Motion L X} {R : X → X}

theorem Raise.iter (h : Raise T u a b) : ∃ n, T.f^[n] a = b := by
  induction h with
  | start => exact ⟨0,rfl⟩
  | next _ _ ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨n+1,by rw [Function.iterate_succ_apply',e]⟩

theorem tower_hit {n : ℕ} (h : First a (tower T u n)) :
    ∃ b, First b u ∧ Raise T u b a := by
  induction n generalizing a with
  | zero => exact (first_nil _ h).elim
  | succ n ih =>
    rcases first_append.mp h with k|⟨e,k⟩
    · exact ⟨a,k,.start⟩
    obtain ⟨c,hc,rfl⟩ := T.map_first k
    obtain ⟨b,hb,l⟩ := ih hc
    exact ⟨b,hb,l.next e⟩

theorem Raise.slide (h : Raise T u a b) (e : T.Covers M R)
    (p : Run M u x (R x)) (l : Shuffle u (a::v)) :
    ∃ (z : G L) (y : X), Legal M z x y ∧ Run M (b::v) y (R y) ∧
      z⁻¹ * word u * T.hom z = word (b::v) := by
  induction h with
  | start => exact ⟨1,x,by simp,p.shuffle l,by simp [l.eq]⟩
  | @next b h k ih =>
    obtain ⟨z,y,hz,hy,he⟩ := ih
    obtain ⟨s,f,r⟩ := run_cons.mp hy
    have hv : Clear (T.f b) v := (clear_cons.mp (l.clear.mp k)).2
    have sw : Shuffle (v++[T.f b]) (T.f b::v) := by
      simpa using Shuffle.slide hv []
    refine ⟨z*gen b,s,hz.mul (legal_gen.mpr f),
      (r.append (run_one.mpr (e f))).shuffle sw,?_⟩
    calc
      _ = (gen b)⁻¹ * (z⁻¹ * word u * T.hom z) * gen (T.f b) := by
        rw [mul_inv_rev,map_mul,T.gen_hom]; simp only [mul_assoc]
      _ = word (v++[T.f b]) := by
        rw [he,word_cons,inv_mul_cancel_left,word_append]; rfl
      _ = _ := sw.eq

def Minimum (T : Rotation L) (M : Motion L X) (g : G L) (x : X) :=
  ∀ (z : G L) (y : X), Legal M z x y → len g ≤ len (z⁻¹*g*T.hom z)

theorem descent (e : T.Covers M R) (p : Run M u x (R x)) (red : Reduced u)
    (mn : Minimum T M (word u) x) (l : Shuffle u (a::(v++[b])))
    {c : L} (h : Raise T u a c) (f : T.f c = bar b) : False := by
  obtain ⟨z,y,hz,hy,he⟩ := h.slide e p l
  obtain ⟨s,hs,_⟩ := run_cons.mp hy
  have le := mn (z*gen c) s (hz.mul (legal_gen.mpr hs))
  have eq : (z*gen c)⁻¹ * word u * T.hom (z*gen c) = word v := by
    calc
      _ = (gen c)⁻¹ * (z⁻¹ * word u * T.hom z) * gen (T.f c) := by
        rw [mul_inv_rev,map_mul,T.gen_hom]; simp only [mul_assoc]
      _ = _ := by
        rw [he,word_cons,inv_mul_cancel_left,word_append,f,gen_bar]
        exact mul_inv_cancel_right _ _
  rw [eq,red.length_eq,l.len,List.length_cons,List.length_append] at le
  have := len_le v
  omega

/-- Rotation preserves a generator's sign. -/
def NoFlip (T : Rotation L) := ∀ (a : L) (k : ℕ), T.f^[k] a ≠ bar a

theorem tower_reduced (e : T.Covers M R) (nf : NoFlip T) (p : Run M u x (R x))
    (red : Reduced u) (mn : Minimum T M (word u) x) (n : ℕ) :
    Reduced (tower T u n) := by
  induction n with
  | zero => exact red_nil
  | succ n ih =>
    rw [tower,reduced_join]
    refine ⟨red,T.map_red ih,?_⟩
    intro b hb hh
    obtain ⟨c,hc,f⟩ := T.map_first hh
    obtain ⟨a,ha,h⟩ := tower_hit hc
    have ne : a ≠ b := by
      rintro rfl
      obtain ⟨k,hk⟩ := h.iter
      exact nf a (k+1) (by rw [Function.iterate_succ_apply',hk,f])
    obtain ⟨v,l⟩ := expose_ends ha hb ne
    exact descent e p red mn l h f

theorem choose_minimum (T : Rotation L) (M : Motion L X) (g : G L) (x : X) :
    ∃ (z : G L) (y : X), Legal M z x y ∧ Minimum T M (z⁻¹*g*T.hom z) y := by
  classical
  let P (n : ℕ) := ∃ (z : G L) (y : X), Legal M z x y ∧ len (z⁻¹*g*T.hom z) = n
  have hex : ∃ n, P n := ⟨len g,1,x,by simp,by simp⟩
  obtain ⟨z,y,hz,he⟩ := Nat.find_spec hex
  refine ⟨z,y,hz,?_⟩
  intro q b hq
  rw [he]
  exact Nat.find_min' hex ⟨z*q,b,hz.mul hq,by rw [mul_inv_rev,map_mul]; simp [mul_assoc]⟩

theorem straighten {N : ℕ} (hN : 0 < N) (e : T.Covers M R) (nf : NoFlip T)
    (per : ∀ z : G L, T.hom^[N] z = z) (p : Legal M g x (R x))
    (tors : twisted T.hom g N = 1) :
    ∃ (z : G L) (y : X), Legal M z x y ∧ z⁻¹*g*T.hom z = 1 ∧ y = R y := by
  obtain ⟨z,y,hz,mn⟩ := choose_minimum T M g x
  let k := z⁻¹*g*T.hom z
  have pk : Legal M k y (R y) := (hz.inv.mul p).mul (T.legal e hz)
  have ek : twisted T.hom k N = 1 := by
    unfold k
    rw [twisted_conj,tors,per]; simp
  have mr : Minimum T M (word (rep k)) y := by rw [word_rep]; exact mn
  have red := tower_reduced e nf pk (rep_red k) mr N
  have l := red.length_eq
  rw [word_tower,word_rep,ek,len_one] at l
  have hk : k = 1 := by
    cases N with
    | zero => contradiction
    | succ n =>
      rw [tower,List.length_append] at l
      have r : rep k = [] := List.length_eq_zero_iff.mp (by omega)
      rw [← word_rep k,r,word_nil]
  refine ⟨z,y,hz,hk,?_⟩
  rw [hk] at pk
  exact legal_one.mp pk

end

end Trace
end OrientedLatticeShift

/-! Replacing each letter by its entire orbit. A dependence in the
quotient alphabet must be visible at each copy of a letter. -/

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {A B : Type} [Alphabet A] [Alphabet B] {a b : A} {u v : List A}

theorem first_of_member (ha : a ∈ u) (h : ∀ b ∈ u, a ≠ b → independent a b) :
    First a u := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    rw [first_cons]
    by_cases e : b = a
    · exact .inl e
    exact .inr ⟨h _ (by simp) (Ne.symm e),ih ((List.mem_cons.mp ha).resolve_left (Ne.symm e))
      (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem shuffle_family (h : u.Perm v)
    (he : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → independent a b) : Shuffle u v := by
  induction u generalizing v with
  | nil => rw [List.perm_nil.mp h.symm]
  | cons a u ih =>
    have ea : a ∈ a::u := by simp
    have f := first_of_member (h.mem_iff.mp ea)
      (fun _ hb => he a ea _ (h.mem_iff.mpr hb))
    obtain ⟨w,k⟩ := f.expose
    have l := (h.trans k.perm).cons_inv
    exact ((ih l (fun _ ha _ hb =>
      he _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))).cons a).trans k.symm

theorem shuffle_blocks (he : ∀ a ∈ u, Clear a v) : Shuffle (u++v) (v++u) := by
  induction u with
  | nil => simp; exact .refl _
  | cons a u ih =>
    have e := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    exact (e.cons a).trans (Shuffle.slide (he a (by simp)) u).symm

theorem all_first (h : u.Nodup) (e : ∀ a ∈ u, First a v) :
    ∃ w, Shuffle v (u++w) := by
  induction u generalizing v with
  | nil => exact ⟨_,.refl _⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp h
    obtain ⟨p,hp⟩ := (e a (by simp)).expose
    have f (b : A) (hb : b ∈ u) : First b p := by
      rcases first_cons.mp ((hp.first b).mp (e b (List.mem_cons_of_mem _ hb))) with rfl|k
      · contradiction
      exact k.2
    obtain ⟨w,hw⟩ := ih hu f
    exact ⟨w,hp.trans (hw.cons a)⟩

/-- A uniform finite fiber above each small letter. -/
structure Expansion (A B : Type) [Alphabet A] [Alphabet B] (N : ℕ) where
  proj : B → A
  fiber : A → List B
  size : ∀ a, (fiber a).length = N
  nd : ∀ a, (fiber a).Nodup
  mem : ∀ {a b}, b ∈ fiber a ↔ proj b = a
  flip : ∀ a, proj (bar a) = bar (proj a)
  same : ∀ {a b}, proj a = proj b → a ≠ b → independent a b
  lift_ind : ∀ {a b}, independent (proj a) (proj b) → independent a b
  detect : ∀ {b a}, Clear b (fiber a) → independent (proj b) a

namespace Expansion
variable {N : ℕ} (E : Expansion A B N) {t : B}

theorem family (a : A) : ∀ b ∈ E.fiber a, ∀ c ∈ E.fiber a, b ≠ c → independent b c :=
  fun _ hb _ hc => E.same ((E.mem.mp hb).trans (E.mem.mp hc).symm)

theorem fiber_perm (a : A) {w : List B} (h : w.Nodup) (e : ∀ b, b ∈ w ↔ E.proj b = a) :
    Shuffle (E.fiber a) w :=
  shuffle_family ((List.perm_ext_iff_of_nodup (E.nd a) h).mpr
    (fun b => E.mem.trans (e b).symm)) (E.family a)

theorem fiber_flip (a : A) : Shuffle (E.fiber (bar a)) (back (E.fiber a)) := by
  have inj : Function.Injective (bar : B → B) := Function.LeftInverse.injective Alphabet.inv_inv
  apply E.fiber_perm
  · exact (List.reverse_perm _).nodup_iff.mpr (E.nd a) |>.map inj
  intro b
  simp only [back,List.mem_map,List.mem_reverse,E.mem]
  constructor
  · rintro ⟨c,hc,rfl⟩
    rw [E.flip,hc]
  intro e
  exact ⟨bar b,by rw [E.flip,e,Alphabet.inv_inv],Alphabet.inv_inv b⟩

theorem fiber_swap (h : independent a b) :
    Shuffle (E.fiber a ++ E.fiber b) (E.fiber b ++ E.fiber a) := by
  apply shuffle_blocks
  intro x hx y hy
  apply E.lift_ind
  rw [E.mem.mp hx,E.mem.mp hy]
  exact h

def hom : G A →* G B :=
  lift (fun a => word (E.fiber a)) ⟨fun a => (E.fiber_flip a).eq.trans (word_back _),
    fun h => (E.fiber_swap h).eq⟩

@[simp] theorem hom_gen (a : A) : E.hom (gen a) = word (E.fiber a) := lift_gen _ _ _

theorem hom_word (u : List A) : E.hom (word u) = word (u.flatMap E.fiber) := by
  induction u <;> simp [word_cons,word_append, *]

theorem project_first (h : First t (u.flatMap E.fiber)) : First (E.proj t) u := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons a u ih =>
    rw [List.flatMap_cons,first_append] at h
    rw [first_cons]
    rcases h with h|⟨e,h⟩
    · exact .inl (E.mem.mp h.mem).symm
    exact .inr ⟨E.detect e,ih h⟩

theorem fiber_red (a : A) : Reduced (E.fiber a) := by
  suffices ∀ v : List B, (∀ b ∈ v, E.proj b = a) → Reduced v from
    this _ (fun _ h => E.mem.mp h)
  intro v
  induction v with
  | nil => exact fun _ => red_nil
  | cons b v ih =>
    intro e
    refine red_cons.mpr ⟨ih (fun c hc => e c (List.mem_cons_of_mem _ hc)),?_⟩
    intro h
    have f := e _ (List.mem_cons_of_mem _ h.mem)
    rw [E.flip,e b (by simp)] at f
    exact Alphabet.ne _ f

theorem red (h : Reduced u) : Reduced (u.flatMap E.fiber) := by
  induction u with
  | nil => exact red_nil
  | cons a u ih =>
    obtain ⟨r,t⟩ := red_cons.mp h
    rw [List.flatMap_cons,reduced_join]
    refine ⟨E.fiber_red _,ih r,?_⟩
    intro b hb hh
    have e := E.project_first hh
    rw [E.flip,E.mem.mp hb.mem] at e
    exact t e

theorem length (g : G A) : len (E.hom g) = N * len g := by
  have l (u : List A) : (u.flatMap E.fiber).length = N * u.length := by
    induction u <;> simp [ *,E.size,Nat.mul_succ,Nat.add_comm]
  have h := (E.red (rep_red g)).length_eq
  rw [l,← E.hom_word,word_rep] at h
  exact h

theorem injective (hN : 0 < N) : Function.Injective E.hom := by
  intro g h e
  by_contra ne
  have l := E.length (g*h⁻¹)
  rw [map_mul,map_inv,e,mul_inv_cancel,len_one] at l
  have hp := len_pos.mpr (show g*h⁻¹ ≠ 1 from fun ee => ne (mul_inv_eq_one.mp ee))
  exact (Nat.mul_pos hN hp).ne l

/-- An action on letters with finite orbits, exactly the fibers of E. -/
structure Orbit (T : Rotation B) : Prop where
  onto : Function.Surjective T.f
  stable : ∀ b, E.proj (T.f b) = E.proj b
  full : ∀ b c, E.proj b = E.proj c → ∃ k : ℕ, T.f^[k] b = c

variable {E} {T : Rotation B}

theorem Orbit.member (o : E.Orbit T) (a : A) :
    Shuffle (E.fiber a) ((E.fiber a).map T.f) := by
  apply E.fiber_perm a ((E.nd _).map T.inj)
  intro b
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact (o.stable _).trans (E.mem.mp hc)
  intro h
  obtain ⟨c,rfl⟩ := o.onto b
  exact List.mem_map.mpr ⟨c,E.mem.mpr ((o.stable c).symm.trans h),rfl⟩

theorem Orbit.fixed (o : E.Orbit T) (g : G A) : T.hom (E.hom g) = E.hom g := by
  obtain ⟨u,rfl⟩ := exists_word g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [word_cons,map_mul,map_mul,ih,hom_gen,T.map_word,(o.member a).eq]

theorem Orbit.first_all (o : E.Orbit T) {u : List B} (h : Shuffle u (u.map T.f))
    {b : B} (hb : First b u) : ∀ a ∈ E.fiber (E.proj b), First a u := by
  intro a ha
  obtain ⟨n,rfl⟩ := o.full b a (E.mem.mp ha).symm
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (h.first _).mpr
    apply T.first_map
    apply ih
    rw [Function.iterate_succ_apply',E.mem,o.stable] at ha
    exact E.mem.mpr ha

theorem Orbit.range (o : E.Orbit T) (hN : 0 < N) (g : G B) (hg : T.hom g = g) :
    ∃ h, E.hom h = g := by
  by_cases he : g = 1
  · exact ⟨1,by simp [he]⟩
  have h := (rep_red g).unique (T.map_red (rep_red g))
    (by rw [← T.map_word,word_rep,hg])
  have p : ∃ b, First b (rep g) := by
    have hp : rep g ≠ [] := List.length_pos_iff.mp (len_pos.mpr he)
    cases hh : rep g with
    | nil => exact (hp hh).elim
    | cons b u => exact ⟨b,first_cons_self _ _⟩
  obtain ⟨b,hb⟩ := p
  obtain ⟨v,hv⟩ := all_first (E.nd _) (o.first_all h hb)
  have eg : g = E.hom (gen (E.proj b)) * word v := by
    rw [hom_gen,← word_append,← hv.eq,word_rep]
  have ef : T.hom (word v) = word v := by
    rw [eg,map_mul,o.fixed] at hg
    exact mul_left_cancel hg
  have l : len (word v) < len g := by
    have lv := hv.len
    rw [List.length_append,E.size] at lv
    change len (word v) < (rep g).length
    have := len_le v
    omega
  obtain ⟨k,hk⟩ := o.range hN (word v) ef
  exact ⟨gen (E.proj b) * k,by rw [map_mul,hk,← eg]⟩
termination_by len g

theorem equivariant (E : Expansion A B N) {S : Rotation A} (onto : Function.Surjective T.f)
    (h : ∀ b, E.proj (T.f b) = S.f (E.proj b)) (g : G A) :
    T.hom (E.hom g) = E.hom (S.hom g) := by
  have perm (a : A) : Shuffle (E.fiber (S.f a)) ((E.fiber a).map T.f) := by
    apply E.fiber_perm _ ((E.nd _).map T.inj)
    intro b
    obtain ⟨c,rfl⟩ := onto b
    rw [h]
    constructor
    · intro hc
      obtain ⟨d,hd,e⟩ := List.mem_map.mp hc
      cases T.inj e
      rw [E.mem.mp hd]
    exact fun e => List.mem_map.mpr ⟨c,E.mem.mpr (S.inj e),rfl⟩
  obtain ⟨u,rfl⟩ := exists_word g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [word_cons,map_mul,map_mul,map_mul S.hom,map_mul,ih,S.gen_hom,
      hom_gen,hom_gen,T.map_word,(perm a).eq]

end Expansion

end

end Trace
end OrientedLatticeShift

/-! Motion on a cyclic word with 3N sites. The projection modulo three
groups together the simultaneous copies of a move. -/

namespace OrientedLatticeShift
namespace Sites
open Trace Tokens

noncomputable section

abbrev RingSite (N : ℕ) := ZMod (3*N)
abbrev J := ZMod 3

variable {N : ℕ} [NeZero N] {V : Type} {E : Network V}

variable {I : Type} [AddCommGroup I] [One I]

@[ext] structure Slot (I : Type) {V : Type} (E : Network V) where
  pos : I
  move : Edge E

def Near (i j : I) := i = j+1 ∨ j = i+1

theorem near_symm {i j : I} (e : Near i j) : Near j i := Or.symm e

@[simp] theorem near_add (i j k : I) : Near (i+k) (j+k) ↔ Near i j := by
  simp [Near,add_right_comm _ k (1 : I)]

@[simp] theorem near_sub (i j k : I) : Near (i-k) (j-k) ↔ Near i j := by
  simp only [sub_eq_add_neg,near_add]

instance : Alphabet (Slot I E) where
  bar a := ⟨a.pos,bar a.move⟩
  inv_inv a := by simp
  ne a e := Alphabet.ne _ (congrArg Slot.move e)
  independent a b := a.pos ≠ b.pos ∧ (Near a.pos b.pos → independent a.move b.move)
  irrefl a h := h.1 rfl
  symm h := ⟨h.1.symm,fun e => Alphabet.symm (h.2 (near_symm e))⟩
  inv := by intros; simp

variable {a b : Slot I E}

theorem sep_slots : independent a b ↔
    a.pos ≠ b.pos ∧ (Near a.pos b.pos → independent a.move b.move) := Iff.rfl

@[simp] theorem slot_bar_move (a : Slot I E) : (bar a).move = bar a.move := rfl
@[simp] theorem slot_bar_pos (a : Slot I E) : (bar a).pos = a.pos := rfl

def rot (k : I) : Rotation (Slot I E) where
  f a := ⟨a.pos + k,a.move⟩
  inj := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    simp [Slot.mk.injEq]
  inv _ := rfl
  ind := by simp [sep_slots]
  reflect := by simp [sep_slots]

theorem rot_onto (k : I) :
    Function.Surjective (rot (E := E) k).f := by
  intro a
  exact ⟨⟨a.pos-k,a.move⟩,by simp [rot]⟩

theorem no_flip (k : I) : NoFlip (rot (E := E) k) := by
  intro a n
  have h : ((rot k).f^[n] a).move = a.move := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih
  intro e
  rw [e,slot_bar_move] at h
  exact Alphabet.ne _ h

abbrev B (I : Type) [AddCommGroup I] [One I] {V : Type} (E : Network V) := G (Slot I E)

def spin (k : I) : B I E →* B I E := (rot k).hom

@[simp] theorem spin_gen (k : I) (a : Slot I E) :
    spin k (gen a) = gen (⟨a.pos+k,a.move⟩ : Slot I E) := (rot k).gen_hom a

@[simp] theorem spin_zero (g : B I E) : spin 0 g = g := by
  have h : spin (0 : I) = MonoidHom.id (B I E) := by
    apply hom_ext
    intro a
    simp
  rw [h]; rfl

theorem spin_add (k l : I) (g : B I E) : spin (k+l) g = spin k (spin l g) := by
  have h : spin (k+l) = (spin (E := E) k).comp (spin l) := by
    apply hom_ext
    intro a
    simp [add_assoc,add_comm k l]
  rw [h]; rfl

@[simp] theorem spin_len (k : I) (g : B I E) : len (spin k g) = len g :=
  (rot k).length_eq g

theorem spin_iter (k : I) (n : ℕ) (g : B I E) : (spin k)^[n] g = spin (n • k) g := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,succ_nsmul',spin_add]

def roll (k : I) (x : I → V) (i : I) := x (i-k)

omit [One I] in
@[simp] theorem roll_zero (x : I → V) : roll 0 x = x := by ext; simp [roll]

omit [One I] in
theorem roll_add (k l : I) (x : I → V) : roll (k+l) x = roll k (roll l x) := by
  ext
  simp [roll,sub_add_eq_sub_sub]

def Valid (x : I → V) := ∀ i j, Near i j → x i ≠ x j

variable {x y z : I → V}

structure Act (a : Slot I E) (x y : I → V) : Prop where
  initial : x a.pos = a.move.src
  final : y a.pos = a.move.dst
  fixed : ∀ i, i ≠ a.pos → y i = x i
  ok : Valid x
  ok' : Valid y

theorem Act.rev (h : Act a x y) : Act (bar a) y x :=
  ⟨h.final,h.initial,fun i e => (h.fixed i e).symm,h.ok',h.ok⟩

theorem Act.det (h : Act a x y) (k : Act a x z) : y = z := by
  ext i
  by_cases e : i = a.pos
  · subst i; exact h.final.trans k.final.symm
  exact (h.fixed i e).trans (k.fixed i e).symm

theorem act_square (l : independent a b) (h : Act a x y) (k : Act b y z) :
    ∃ t, Act b x t ∧ Act a t z := by
  classical
  let t := fun i => if i = b.pos then b.move.dst else x i
  have ht : Valid t := by
    have hb (j : I) (e : j ≠ b.pos) (n : Near b.pos j) : b.move.dst ≠ x j := by
      by_cases eq : j = a.pos
      · subst j
        rw [h.initial]
        exact fun ee => sep (l.2 (near_symm n)) a.move.left (.inr ee.symm)
      rw [← h.fixed _ eq,← k.fixed _ e,← k.final]
      exact k.ok' _ _ n
    intro i j e
    by_cases hi : i = b.pos
    · subst i
      have hj : j ≠ b.pos := by
        rintro rfl; exact h.ok _ _ e rfl
      simpa only [t,if_pos rfl,if_neg hj] using hb _ hj e
    by_cases hj : j = b.pos
    · subst j
      simpa only [t,if_pos rfl,if_neg hi] using (hb _ hi (near_symm e)).symm
    simpa only [t,if_neg hj,if_neg hi] using h.ok _ _ e
  refine ⟨t,⟨(h.fixed _ l.1.symm).symm.trans k.initial,if_pos rfl,
    fun _ e => if_neg e,h.ok,ht⟩,⟨?_,(k.fixed _ l.1).trans h.final,?_,ht,k.ok'⟩⟩
  · simpa only [t,if_neg l.1] using h.initial
  intro i hi
  by_cases e : i = b.pos
  · subst i; simpa only [t,if_pos rfl] using k.final
  simp only [t,if_neg e,k.fixed _ e,h.fixed _ hi]

def motion (I : Type) [AddCommGroup I] [One I] (E : Network V) : Motion (Slot I E) (I → V) where
  step := Act
  rev := Act.rev
  det := Act.det
  square := act_square

theorem Valid.roll_valid (h : Valid x) (k : I) : Valid (roll k x) :=
  fun i j e => h _ _ ((near_sub i j k).mpr e)

theorem covers_rot (k : I) : (rot k).Covers (motion I E) (roll k) := by
  intro a x y h
  change Act _ _ _ at h
  change Act ⟨a.pos+k,a.move⟩ (roll k x) (roll k y)
  refine ⟨?_,?_,?_,h.ok.roll_valid _,h.ok'.roll_valid _⟩
  · simpa [roll] using h.initial
  · simpa [roll] using h.final
  intro i e
  exact h.fixed _ (fun eq => e (sub_eq_iff_eq_add.mp eq))

theorem roll_legal (k : I) {g : B I E} (h : Legal (motion I E) g x y) :
    Legal (motion I E) (spin k g) (roll k x) (roll k y) := (rot k).legal (covers_rot k) h

theorem end_valid {g : B I E} (h : Legal (motion I E) g x y) (hx : Valid x) : Valid y := by
  change Run _ (rep g) x y at h
  generalize rep g = u at h
  induction u generalizing x with
  | nil => rwa [← run_nil.mp h]
  | cons a u ih =>
    obtain ⟨_,e,k⟩ := run_cons.mp h
    exact ih (Act.ok' e) k

theorem near3 {i j : J} (h : i ≠ j) : Near i j := by
  unfold Near
  revert i j; decide

theorem prev3 (i : J) : i - 1 = (prev i : J) := by
  have e : ∀ i : Fin 3, (i : J)-1 = (prev i : J) := by decide
  exact e i

def erase (E : Network V) : Relabel (Slot J E) (Edge E) where
  f := Slot.move
  inv _ := rfl
  ind h := h.2 (near3 h.1)

theorem erase_spin (g : B J E) (k : J) : (erase E).hom (spin k g) = (erase E).hom g := by
  obtain ⟨u,rfl⟩ := exists_word g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [word_cons,map_mul,map_mul,map_mul,ih,spin_gen,Relabel.gen_hom,Relabel.gen_hom]
    rfl

def lane (N : ℕ) : RingSite N →+* J :=
  ZMod.castHom (by exact dvd_mul_right 3 N) _

def pick (i : J) (k : Fin N) : RingSite N := ((i.val + 3*k.val : ℕ) : RingSite N)

omit [NeZero N] in
@[simp] theorem lane_pick (i : J) (k : Fin N) : lane N (pick i k) = i := by
  unfold pick
  rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
    show ((3 : ℕ) : J) = 0 from ZMod.natCast_self _,zero_mul,add_zero]

omit [NeZero N] in
theorem val_pick (i : J) (k : Fin N) : (pick i k).val = i.val + 3*k.val := by
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt i
  omega

omit [NeZero N] in
theorem pick_inj (i : J) : Function.Injective (pick (N := N) i) := by
  intro k l e
  have h := congrArg ZMod.val e
  rw [val_pick,val_pick] at h
  exact Fin.ext (by omega)

theorem repr_site (t : RingSite N) : ∃ k : Fin N, pick (lane N t) k = t := by
  have he : lane N t = (t.val : J) := by rw [← map_natCast (lane N),ZMod.natCast_zmod_val]
  have h := ZMod.val_lt t
  refine ⟨⟨t.val/3,by omega⟩,?_⟩
  apply ZMod.val_injective
  rw [val_pick,he,ZMod.val_natCast]
  dsimp
  omega

theorem lane_eq {s t : RingSite N} (e : lane N s = lane N t) :
    ∃ k : ℕ, s + k • (3 : RingSite N) = t := by
  obtain ⟨k,hk⟩ := repr_site (t-s)
  rw [map_sub,e,sub_self] at hk
  refine ⟨k.val,?_⟩
  rw [nsmul_eq_mul,mul_comm _ (3 : RingSite N)]
  unfold pick at hk
  rw [ZMod.val_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] at hk
  rw [hk,add_sub_cancel]

omit [NeZero N] in
theorem site_period : N • (3 : RingSite N) = 0 := by
  rw [nsmul_eq_mul,mul_comm]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (3*N)

omit [NeZero N] in
theorem lane_near {s t : RingSite N} (h : Near s t) : Near (lane N s) (lane N t) := by
  rcases h with rfl|rfl <;> simp [Near]

omit [NeZero N] in
theorem lane_near_lift (s : RingSite N) (i : J) (h : Near (lane N s) i) :
    ∃ t, lane N t = i ∧ Near s t := by
  rcases h with h|h
  · exact ⟨s-1,by rw [map_sub,map_one,h,add_sub_cancel_right],.inl (sub_add_cancel _ _).symm⟩
  exact ⟨s+1,by rw [map_add,map_one,h],.inr rfl⟩

section
variable {a : Slot J E} {b : Slot (RingSite N) E}

def proj (b : Slot (RingSite N) E) : Slot J E := ⟨lane N b.pos,b.move⟩

def bundle (N : ℕ) (a : Slot J E) : List (Slot (RingSite N) E) :=
  List.ofFn (fun k : Fin N => ⟨pick a.pos k,a.move⟩)

theorem in_bundle : b ∈ bundle N a ↔ proj b = a := by
  rw [bundle,List.mem_ofFn]
  constructor
  · rintro ⟨k,rfl⟩
    simp [proj]
  intro h
  obtain ⟨k,hk⟩ := repr_site b.pos
  subst a
  exact ⟨k,by simp [proj,hk]⟩

theorem near3_ne (i : J) : ¬Near i i := by
  simp [Near]

def expand (E : Network V) (N : ℕ) [NeZero N] :
    Expansion (Slot J E) (Slot (RingSite N) E) N where
  proj := proj
  fiber := bundle N
  size a := List.length_ofFn
  nd a := List.nodup_ofFn.mpr fun _ _ e => pick_inj a.pos (congrArg Slot.pos e)
  mem := in_bundle
  flip _ := rfl
  same := by
    intro a b e ne
    have he : lane N a.pos = lane N b.pos := congrArg Slot.pos e
    refine ⟨fun k => ne (Slot.ext k (congrArg (Slot.move (I := J)) e)),?_⟩
    intro h
    have hm := lane_near h
    rw [he] at hm
    exact (near3_ne _ hm).elim
  lift_ind := by
    intro a b h
    exact ⟨fun he => h.1 (congrArg (lane N) he),fun n => h.2 (lane_near n)⟩
  detect := by
    intro b a h
    have aux (t : RingSite N) (he : lane N t = a.pos) :
        independent b (⟨t,a.move⟩ : Slot (RingSite N) E) :=
      h _ (in_bundle.mpr (Slot.ext he rfl))
    refine ⟨fun e => (aux _ e).1 rfl,?_⟩
    intro hn
    obtain ⟨t,he,n⟩ := lane_near_lift _ _ hn
    exact (aux _ he).2 n

theorem orbit (E : Network V) (N : ℕ) [NeZero N] :
    (expand E N).Orbit (rot 3) := by
  refine ⟨rot_onto _,?_,?_⟩
  · intro b
    change proj ⟨b.pos+3,b.move⟩ = proj b
    apply Slot.ext
    · change lane N (b.pos + 3) = lane N b.pos
      rw [map_add,map_ofNat,show (3:J) = 0 by decide,add_zero]
    rfl
  intro b c e
  obtain ⟨k,hk⟩ := lane_eq (N := N) (s := b.pos) (t := c.pos) (congrArg Slot.pos e)
  have l (n : ℕ) : (rot (3 : RingSite N)).f^[n] b = ⟨b.pos + n • (3 : RingSite N),b.move⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,succ_nsmul]
      simp [rot,add_assoc]
  exact ⟨k,by rw [l,hk]; exact Slot.ext rfl (congrArg (Slot.move (I := J)) e)⟩

theorem spin_expand (k : RingSite N) (g : B J E) :
    spin k ((expand E N).hom g) = (expand E N).hom (spin (lane N k) g) := by
  apply (expand E N).equivariant (T := rot k) (S := rot (lane N k)) (rot_onto k)
  intro b
  exact Slot.ext (map_add (lane N) b.pos k) rfl

end

omit [NeZero N] in
theorem spin_three_period (g : B (RingSite N) E) : (spin (3 : RingSite N))^[N] g = g := by
  rw [spin_iter,site_period,spin_zero]

def repeatFrame (N : ℕ) (x : Frame V) (t : RingSite N) : V := x (lane N t)

theorem lane_onto (N : ℕ) [NeZero N] : Function.Surjective (lane N) :=
  fun i => ⟨pick i (0 : Fin N),lane_pick i _⟩

theorem repeat_inj : Function.Injective (repeatFrame (V := V) N) := by
  intro x y e
  ext i
  obtain ⟨t,ht⟩ := lane_onto N i
  exact ht ▸ congrFun e t

omit [NeZero N] in
theorem repeat_roll (x : Frame V) : roll 1 (repeatFrame N x) = repeatFrame N (turn x) := by
  ext t
  change x (lane N (t-1)) = x (prev (lane N t))
  rw [map_sub,map_one,prev3]

theorem repeat_of_fixed {x : RingSite N → V} (v : Valid x) (h : x = roll 3 x) :
    ∃ y : Frame V, x = repeatFrame N y := by
  have step (s : RingSite N) : x (s+3) = x s := by
    simpa [roll] using congrFun h (s+3)
  have constant {s t : RingSite N} (he : lane N s = lane N t) : x s = x t := by
    obtain ⟨k,hk⟩ := lane_eq he
    rw [← hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,← add_assoc,step,← ih]
  let f (i : J) := x (pick i (0 : Fin N))
  have eq (t : RingSite N) : f (lane N t) = x t := constant (lane_pick _ _)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    obtain ⟨s,hs⟩ := lane_onto N i
    obtain ⟨t,ht,l⟩ := lane_near_lift s j (by rw [hs]; exact near3 ne)
    apply v _ _ l
    rw [← eq s,← eq t,hs,ht,e]
  exact ⟨⟨f,inj⟩,funext fun t => (eq t).symm⟩

theorem unchanged {u : List (Slot I E)} (p : Run (motion I E) u x y) {i : I}
    (h : ∀ b ∈ u, i ≠ b.pos) : y i = x i := by
  induction u generalizing x with
  | nil => rw [run_nil.mp p]
  | cons a u ih =>
    obtain ⟨s,e,k⟩ := run_cons.mp p
    exact (ih k (fun b hb => h _ (List.mem_cons_of_mem _ hb))).trans (Act.fixed e _ (h a (by simp)))

theorem once {u : List (Slot I E)} (p : Run (motion I E) u x y)
    (nd : (u.map Slot.pos).Nodup) (ha : a ∈ u) :
    x a.pos = a.move.src ∧ y a.pos = a.move.dst := by
  induction u generalizing x with
  | nil => contradiction
  | cons b u ih =>
    obtain ⟨s,e,k⟩ := run_cons.mp p
    rw [List.map_cons,List.nodup_cons] at nd
    have h (c : Slot I E) (hc : c ∈ u) : b.pos ≠ c.pos :=
      fun l => nd.1 (List.mem_map.mpr ⟨c,hc,l.symm⟩)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨Act.initial e,(unchanged k h).trans (Act.final e)⟩
    obtain ⟨l,r⟩ := ih k nd.2 ha
    exact ⟨(Act.fixed e _ (h a ha).symm).symm.trans l,r⟩

omit [NeZero N] in
theorem valid_repeat (x : Frame V) : Valid (repeatFrame N x) := by
  intro i j h e
  have l := x.injective e
  have hh := lane_near h
  change lane N i = lane N j at l
  rw [l] at hh
  exact near3_ne _ hh

theorem run_bundle {x : Frame V} {y : RingSite N → V} {a : Slot J E}
    (p : Run (motion (RingSite N) E) (bundle N a) (repeatFrame N x) y) :
    ∃ z : Frame V, Step a.move x z ∧ y = repeatFrame N z := by
  have hv := end_valid p.legal (valid_repeat x)
  have eh : roll 3 (repeatFrame N x) = repeatFrame N x := by
    ext t
    simp [roll,repeatFrame,map_ofNat,show (3:J) = 0 by decide]
  have ef : spin (3 : RingSite N) (word (bundle N a)) = word (bundle N a) := by
    have l := (orbit E N).fixed (gen a)
    rw [Expansion.hom_gen] at l
    exact l
  have hq := roll_legal 3 p.legal
  rw [ef,eh] at hq
  obtain ⟨z,hz⟩ := repeat_of_fixed hv (p.legal.det hq)
  subst y
  obtain ⟨t,ht⟩ := lane_onto N a.pos
  have nd : ((bundle N a).map Slot.pos).Nodup := by
    simp only [bundle,List.map_ofFn,List.nodup_ofFn]
    exact pick_inj a.pos
  have h := once p nd (a := ⟨t,a.move⟩) (in_bundle.mpr (Slot.ext ht rfl))
  change x (lane N t) = a.move.src ∧ z (lane N t) = a.move.dst at h
  rw [ht] at h
  refine ⟨z,⟨a.pos,h.1,h.2,?_⟩,rfl⟩
  intro j hj
  obtain ⟨s,hs⟩ := lane_onto N j
  have e : z (lane N s) = x (lane N s) := by
    apply unchanged p
    intro b hb k
    have f : lane N b.pos = a.pos := congrArg Slot.pos (in_bundle.mp hb)
    exact hj (hs.symm.trans ((congrArg (lane N) k).trans f))
  rw [hs] at e
  exact e

theorem collapse_run {x y : Frame V} {u : List (Slot J E)}
    (p : Run (motion (RingSite N) E) (u.flatMap (bundle N)) (repeatFrame N x) (repeatFrame N y)) :
    Run (tokens E) (u.map (erase E).f) x y := by
  induction u generalizing x with
  | nil => exact repeat_inj (run_nil.mp p)
  | cons a u ih =>
    rw [List.flatMap_cons,run_append] at p
    obtain ⟨s,e,k⟩ := p
    obtain ⟨z,hz,rfl⟩ := run_bundle e
    exact run_cons.mpr ⟨z,hz,ih k⟩

theorem collapse {x y : Frame V} {g : B J E}
    (p : Legal (motion (RingSite N) E) ((expand E N).hom g) (repeatFrame N x) (repeatFrame N y)) :
    Legal (tokens E) ((erase E).hom g) x y := by
  have r := (expand E N).red (rep_red g)
  have q := p.run (( (expand E N).hom_word (rep g)).symm.trans
    (congrArg _ (word_rep g))) r
  have he := (collapse_run q).legal
  rw [← Relabel.map_word,word_rep] at he
  exact he

end

end Sites
end OrientedLatticeShift

/-! Extracting a short motion of three tokens from periodic transport.
The additive index group will be the lattice. -/

namespace OrientedLatticeShift
namespace Sites
open Trace Tokens

noncomputable section

variable {N D : ℕ} {V : Type} {E : Network V} {Λ : Type} [AddCommGroup Λ]
  {H : Λ →+ RingSite N} {U : RingSite N → V} {P : Λ → B (RingSite N) E}

structure Transport (H : Λ →+ RingSite N) (U : RingSite N → V) (P : Λ → B (RingSite N) E) :
    Prop where
  valid : Valid U
  cocycle : ∀ g h, P (g+h) = P g * spin (H g) (P h)
  legal : ∀ g, Legal (motion (RingSite N) E) (P g) U (roll (H g) U)

namespace Transport

theorem zero (p : Transport H U P) : P 0 = 1 := by
  have h := p.cocycle 0 0
  rw [zero_add,map_zero,spin_zero] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem power (p : Transport H U P) (g : Λ) (n : ℕ) :
    P (n • g) = twisted (spin (H g)) (P g) n := by
  induction n with
  | zero => rw [zero_smul,p.zero,twisted]
  | succ n ih => rw [succ_nsmul',p.cocycle,ih,twisted]

theorem len_power (p : Transport H U P) (g : Λ) (n : ℕ) :
    len (P (n • g)) ≤ n * len (P g) := by
  induction n with
  | zero => simp [p.zero]
  | succ n ih =>
    rw [succ_nsmul,p.cocycle,Nat.succ_mul n]
    refine Nat.le_trans (len_mul _ _) ?_
    rw [spin_len]; exact Nat.add_le_add_right ih _

def change (P : Λ → B (RingSite N) E) (H : Λ →+ RingSite N) (z : B (RingSite N) E)
    (g : Λ) : B (RingSite N) E := z⁻¹ * P g * spin (H g) z

theorem at_state {z : B (RingSite N) E} {Y : RingSite N → V} (p : Transport H U P)
    (h : Legal (motion (RingSite N) E) z U Y) : Transport H Y (change P H z) where
  valid := end_valid h p.valid
  legal g := (h.inv.mul (p.legal g)).mul (roll_legal _ h)
  cocycle g k := by
    unfold change
    rw [p.cocycle,map_add,spin_add,map_mul,map_mul,map_inv]
    simp [mul_assoc]

theorem change_len (z : B (RingSite N) E) (H : Λ →+ RingSite N)
    (P : Λ → B (RingSite N) E) (g : Λ) :
    len (change P H z g) ≤ 2*len z + len (P g) := by
  unfold change
  have a := len_mul z⁻¹ (P g)
  rw [len_inv] at a
  have b := len_mul (z⁻¹ * P g) (spin (H g) z)
  rw [spin_len] at b
  omega

end Transport

/-- A transport with a uniform additive allowance after a base change. -/
def Bounded (P : Λ → B (RingSite N) E) (D : ℕ) (g : Λ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, len (P ((N*n) • g)) ≤ c + N * ((2*D*N)*n)

theorem Transport.bounded (p : Transport H U P) (z : B (RingSite N) E)
    {g : Λ} (e : len (P (N • g)) ≤ N * (2*N*D)) :
    Bounded (Transport.change P H z) D g := by
  refine ⟨2*len z,fun n => ?_⟩
  refine (Transport.change_len z H P _).trans (Nat.add_le_add_left ?_ _)
  rw [Nat.mul_comm N n,mul_smul]
  exact (p.len_power _ n).trans ((Nat.mul_le_mul_left _ e).trans (by apply le_of_eq; ring))

variable [NeZero N]

theorem Transport.normalize (p : Transport H U P) (η : Λ) (ht : H η = 3)
    (period : P (N • η) = 1) :
    ∃ (z : B (RingSite N) E) (x : Frame V),
      Legal (motion (RingSite N) E) z U (repeatFrame N x) ∧
      Transport.change P H z η = 1 := by
  have l := p.legal η
  rw [ht] at l
  rw [p.power,ht] at period
  obtain ⟨z,y,hz,h,e⟩ := straighten (NeZero.pos N) (covers_rot (3 : RingSite N))
    (no_flip _) spin_three_period l period
  obtain ⟨x,rfl⟩ := repeat_of_fixed (end_valid hz p.valid) e
  exact ⟨z,x,hz,by unfold Transport.change; rw [ht]; exact h⟩

theorem Transport.descend (p : Transport H U P) (η : Λ) (ht : H η = 3) (h : P η = 1) :
    ∃ F : Λ → B J E, ∀ g, (expand E N).hom (F g) = P g := by
  suffices hs : ∀ g, ∃ k, (expand E N).hom k = P g from Classical.axiomOfChoice hs
  intro g
  have k := p.cocycle η g
  rw [add_comm,p.cocycle,h,ht,one_mul,map_one,mul_one] at k
  exact (orbit E N).range (NeZero.pos N) _ k.symm

variable {x : Frame V} {F : Λ → B J E}

def moveAt (F : Λ → B J E) (g : Λ) : G (Edge E) := (erase E).hom (F g)

theorem Transport.compact_add (p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) (g h : Λ) :
    moveAt F (g+h) = moveAt F g * moveAt F h := by
  have eq : F (g+h) = F g * spin (lane N (H g)) (F h) := by
    apply (expand E N).injective (NeZero.pos N)
    rw [f,p.cocycle,map_mul,← spin_expand,f,f]
  unfold moveAt
  rw [eq,map_mul,erase_spin]

theorem Transport.compact_zero (_p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) {g : Λ} (e : P g = 1) :
    moveAt F g = 1 := by
  have eq : F g = 1 := (expand E N).injective (NeZero.pos N) (by rw [f,e,map_one])
  simp [moveAt,eq]

theorem Transport.compact_pow (p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) (g : Λ) (n : ℕ) :
    moveAt F (n • g) = (moveAt F g)^n := by
  induction n with
  | zero => rw [zero_smul,p.compact_zero f p.zero,pow_zero]
  | succ n ih => rw [succ_nsmul,p.compact_add f,ih,pow_succ]

theorem Transport.compact_legal (p : Transport H (repeatFrame N x) P)
    (f : ∀ g, (expand E N).hom (F g) = P g) {g : Λ} (e : H g = 1) :
    Legal (tokens E) (moveAt F g) x (turn x) := by
  have l := p.legal g
  rw [← f,e,repeat_roll] at l
  exact collapse l

theorem Transport.compact_bound (p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) {g : Λ} (e : Bounded P D g) :
    Bound (moveAt F g) D := by
  obtain ⟨c,hc⟩ := e
  have hN := NeZero.pos N
  refine ⟨N,c,hN,fun n => ?_⟩
  apply (Nat.mul_le_mul_left_iff hN).mp
  rw [← p.compact_pow f,Nat.mul_add N c]
  have h : c ≤ N*c := by simpa only [one_mul] using Nat.mul_le_mul_right c (show 1 ≤ N from hN)
  refine (Nat.mul_le_mul_left N ((erase E).short (F _))).trans ?_
  rw [← (expand E N).length,f]
  exact (hc n).trans (Nat.add_le_add_right h _)

theorem Transport.short (p : Transport H U P) {a b c : Λ}
    (ha : H a = 1) (hb : H b = 1) (hc : H c = 1)
    (period : P (N • (a+b+c)) = 1)
    (ba : len (P (N • a)) ≤ N*(2*N*D))
    (bb : len (P (N • b)) ≤ N*(2*N*D))
    (bc : len (P (N • c)) ≤ N*(2*N*D)) : Short E D := by
  have ht : H (a+b+c) = 3 := by rw [map_add,map_add,ha,hb,hc]; ring
  obtain ⟨z,x,hz,he⟩ := p.normalize _ ht period
  have q := p.at_state hz
  obtain ⟨F,hf⟩ := q.descend _ ht he
  apply short_of_three (q.compact_legal hf ha) (q.compact_legal hf hb) (q.compact_legal hf hc)
  · show _ * _ = _ * _
    rw [← q.compact_add hf,← q.compact_add hf,add_comm]
  · rw [← q.compact_add hf,← q.compact_add hf]
    exact q.compact_zero hf he
  · exact q.compact_bound hf (p.bounded z ba)
  · exact q.compact_bound hf (p.bounded z bb)
  exact q.compact_bound hf (p.bounded z bc)

end

end Sites
end OrientedLatticeShift

/-! Simultaneous changes of a column of a periodic coloring.
The two-site equation in a route system is the unit-cube condition. -/

namespace OrientedLatticeShift
namespace Sites

open Trace Tokens

noncomputable section

variable {N D k : ℕ} {V : Type} {E : Network V} {I : Type} [AddCommGroup I] [One I]
  {u v : List (Edge E)} {i j : I}

def spell (i : I) (u : List (Edge E)) : B I E := word (u.map (Slot.mk i))

@[simp] theorem spell_nil (i : I) : spell (E := E) i [] = 1 := rfl

theorem spell_cons (i : I) (a : Edge E) (u : List (Edge E)) :
    spell i (a::u) = gen (⟨i,a⟩ : Slot I E) * spell i u := rfl

theorem spell_append (i : I) (u v : List (Edge E)) :
    spell i (u++v) = spell i u * spell i v := by simp only [spell,List.map_append,word_append]

theorem spell_back (i : I) (u : List (Edge E)) : spell i (back u) = (spell i u)⁻¹ := by
  have e : (back u).map (Slot.mk i) = back (u.map (Slot.mk i)) := by
    simp only [back,List.map_reverse,List.map_map]
    rfl
  rw [spell,e,word_back,spell]

@[simp] theorem spin_spell (g i : I) (u : List (Edge E)) :
    spin g (spell i u) = spell (i+g) u := by
  induction u <;> simp [spell_cons, *]

theorem len_spell (i : I) (u : List (Edge E)) : len (spell i u) ≤ u.length := by
  simpa [spell] using len_le (u.map (Slot.mk i))

theorem commute_spell (e : i ≠ j) (h : Near i j → ∀ a ∈ u, ∀ b ∈ v, independent a b) :
    Commute (spell i u) (spell j v) := by
  apply Shuffle.eq (u := u.map (Slot.mk i) ++ v.map (Slot.mk j))
    (v := v.map (Slot.mk j) ++ u.map (Slot.mk i))
  apply shuffle_blocks
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact ⟨e,fun n => h n x hx y hy⟩

def Cube (u v w x y z : List (Edge E)) : Prop :=
  spell (0 : J) u * spell (1 : J) v * spell 0 w * spell 1 x * spell 0 y * spell 1 z = 1

def embedPos (s : RingSite N) (i : J) := i.val + s

theorem embed_inj (s : RingSite N) : Function.Injective (embedPos s) := by
  intro i j h
  unfold embedPos at h
  have e := congrArg (lane N) (add_right_cancel h)
  rw [map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at e
  exact e

def embedPair (s : RingSite N) (E : Network V) : Relabel (Slot J E) (Slot (RingSite N) E) where
  f a := ⟨embedPos s a.pos,a.move⟩
  inv _ := rfl
  ind h := ⟨fun e => h.1 (embed_inj s e),fun _ => h.2 (near3 h.1)⟩

theorem embed_spell (s : RingSite N) (i : J) (u : List (Edge E)) :
    (embedPair s E).hom (spell i u) = spell (embedPos s i) u := by
  rw [spell,Relabel.map_word,List.map_map]; rfl

theorem Cube.place {w x y z : List (Edge E)} (h : Cube u v w x y z) (s : RingSite N) :
    spell s u * spell (s+1) v * spell s w * spell (s+1) x * spell s y * spell (s+1) z = 1 := by
  have e := congrArg (embedPair s E).hom h
  have e0 : embedPos s 0 = s := by simp [embedPos]
  have e1 : embedPos s 1 = s+1 := by rw [embedPos,show (1:J).val = 1 by decide,Nat.cast_one,add_comm]
  simpa only [map_mul,map_one,embed_spell,e0,e1] using e

def Diamond {C : Type} (R : C → C → Prop) (a b c d : C) :=
  R a b ∧ R b d ∧ R a c ∧ R c d

def Box {C : Type} (R : C → C → Prop) (a b c d e f g h : C) :=
  R a b ∧ R a c ∧ R a d ∧ R b e ∧ R c e ∧ R b f ∧ R d f ∧ R c g ∧ R d g ∧
  R e h ∧ R f h ∧ R g h

/-- Each change keeps the two neighbors fixed. The cube equation compares
the six monotone three-step paths. -/
structure Routes {C : Type} (R : C → C → Prop) (E : Network V) (D : ℕ) where
  col : C → V
  path : C → C → C → C → List (Edge E)
  distinct : ∀ {a b}, R a b → col a ≠ col b
  walk : ∀ {a b c d}, Diamond R a b c d → Walk (path a b c d) (col b) (col c)
  avoids : ∀ {a b c d}, Diamond R a b c d → ∀ e ∈ path a b c d, ¬e.has (col a) ∧ ¬e.has (col d)
  bound : ∀ {a b c d}, Diamond R a b c d → (path a b c d).length ≤ D
  rev : ∀ {a b c d}, Diamond R a b c d → path a c b d = back (path a b c d)
  cube : ∀ {a b c d e f g h}, Box R a b c d e f g h →
    Cube (path a b c e) (path c e g h) (path a c d g) (path d g f h)
      (path a d b f) (path b f e h)

variable {x y : I → V}

theorem edit_one (h : Valid x) (a : Edge E) (s : x i = a.src)
    (e : ∀ j, Near i j → ¬a.has (x j)) :
    ∃ y, Act (⟨i,a⟩ : Slot I E) x y ∧ y i = a.dst ∧ ∀ j, j ≠ i → y j = x j := by
  classical
  let y (j : I) := if j = i then a.dst else x j
  have eq : y i = a.dst := if_pos rfl
  have f (j : I) (l : j ≠ i) : y j = x j := if_neg l
  refine ⟨y,⟨s,eq,f,h,?_⟩,eq,f⟩
  intro j k n
  by_cases hj : j = i
  · subst j
    have hk : k ≠ i := by rintro rfl; exact h _ _ n rfl
    rw [eq,f k hk]
    exact fun l => e k n (.inr l.symm)
  by_cases hk : k = i
  · subst k
    rw [eq,f j hj]
    exact fun l => e j (near_symm n) (.inr l)
  rw [f j hj,f k hk]
  exact h _ _ n

theorem edit_path {r : V} (h : Valid x) (p : Walk u (x i) r)
    (e : ∀ a ∈ u, ∀ j, Near i j → ¬a.has (x j)) :
    ∃ y, Legal (motion I E) (spell i u) x y ∧ y i = r ∧ ∀ j, j ≠ i → y j = x j := by
  induction u generalizing x with
  | nil => exact ⟨x,by simp,walk_nil.mp p,fun _ _ => rfl⟩
  | cons a u ih =>
    obtain ⟨s,k⟩ := walk_cons.mp p
    obtain ⟨y,hy,hyi,hyj⟩ := edit_one h a s (e a (by simp))
    have pe (b : Edge E) (hb : b ∈ u) (j : I) (n : Near i j) : ¬b.has (y j) := by
      rw [hyj j (by rintro rfl; exact h _ _ n rfl)]
      exact e _ (List.mem_cons_of_mem _ hb) _ n
    obtain ⟨z,hz,hzi,hzj⟩ := ih hy.ok' (by rw [hyi]; exact k) pe
    exact ⟨z,(legal_gen.mpr hy).mul hz,hzi,fun j l => (hzj _ l).trans (hyj _ l)⟩

section
variable {A H : Type} [Group H] {f g : A → H} {l t : List A}

/-- Ordered multiplication. Independence will allow us to change the
enumeration when our indices wrap around the period. -/
def batch (f : A → H) (l : List A) := (l.map f).prod

@[simp] theorem batch_nil (f : A → H) : batch f [] = 1 := rfl
@[simp] theorem batch_cons (f : A → H) (a : A) (l : List A) :
    batch f (a::l) = f a * batch f l := by simp [batch]

theorem batch_central {b : H} (h : ∀ a ∈ l, Commute b (f a)) :
    Commute b (batch f l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons a l ih =>
    rw [batch_cons]
    exact (h a (by simp)).mul_right (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem batch_perm (h : l.Perm t) (e : ∀ a b, a ≠ b → Commute (f a) (f b)) :
    batch f l = batch f t := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [batch_cons,batch_cons,ih]
  | swap a b l =>
    by_cases z : b = a
    · subst b; rfl
    simp only [batch_cons,← mul_assoc,(e b a z).eq]
  | trans _ _ ih ik => exact ih.trans ik

theorem batch_mul (h : l.Nodup) (e : ∀ a b, a ≠ b → Commute (f a) (g b)) :
    batch f l * batch g l = batch (fun a => f a * g a) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have c : Commute (g a) (batch f l) :=
      batch_central (fun b hb => (e b a (by rintro rfl; contradiction)).symm)
    rw [batch_cons,batch_cons,batch_cons,← ih hl,mul_assoc,← mul_assoc (batch f l),
      ← c.eq,mul_assoc,mul_assoc]

theorem batch_inv (h : l.Nodup) (e : ∀ a b, a ≠ b → Commute (f a) (f b)) :
    batch (fun a => (f a)⁻¹) l = (batch f l)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have c : Commute (f a) (batch f l) :=
      batch_central (fun b hb => e a b (by rintro rfl; contradiction))
    rw [batch_cons,batch_cons,ih hl,c.eq,mul_inv_rev]

theorem batch_map {H' : Type} [Group H'] (φ : H →* H') (f : A → H) (l : List A) :
    φ (batch f l) = batch (fun i => φ (f i)) l := by
  induction l <;> simp [ *]

theorem batch_bound {f : A → B I E} (h : ∀ a, len (f a) ≤ D) (l : List A) :
    len (batch f l) ≤ l.length * D := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [batch_cons,List.length_cons,Nat.succ_mul l.length,Nat.add_comm _ D]
    exact (len_mul _ _).trans (Nat.add_le_add (h _) ih)

end

end

end Sites
end OrientedLatticeShift

/-! Parallel moves on one residue class, including the product equation
for a family of disjoint, translated cubes. -/

namespace OrientedLatticeShift
namespace Sites
open Trace Tokens

noncomputable section

variable {N D : ℕ} {V : Type} {E : Network V}

def offset (j : Fin N) : RingSite N := j.val • (3 : RingSite N)

theorem offset_pick (j : Fin N) : offset j = pick 0 j := by
  simp only [pick,offset,nsmul_eq_mul,ZMod.val_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat,
    mul_comm _ (3 : RingSite N)]

@[simp] theorem lane_offset (j : Fin N) : lane N (offset j) = 0 := by
  rw [offset_pick,lane_pick]

theorem offset_inj : Function.Injective (offset (N := N)) := by
  intro i j e
  rw [offset_pick,offset_pick] at e
  exact pick_inj 0 e

theorem offset_far (s : RingSite N) (i j : Fin N) : ¬ Near (s+offset i) (s+offset j) := by
  intro e
  have h := lane_near e
  simp only [map_add,lane_offset,add_zero] at h
  exact near3_ne _ h

def Far (s t : RingSite N) := s ≠ t ∧ ¬Near s t

theorem far_self (s : RingSite N) {i j : Fin N} (e : i ≠ j) :
    Far (s+offset i) (s+offset j) :=
  ⟨fun h => e (offset_inj (add_left_cancel h)),offset_far s _ _⟩

theorem far_cross (s : RingSite N) {i j : Fin N} (e : i ≠ j) :
    Far (s+offset i) (s+1+offset j) := by
  rw [add_right_comm s 1]
  have l := far_self s e
  refine ⟨fun h => l.2 (.inl h),?_⟩
  rintro (h|h)
  · have q := congrArg (lane N) h
    simp only [map_add,lane_offset,add_zero,map_one,add_assoc] at q
    exact (by decide : (1 : J)+1 ≠ 0) (add_left_cancel (q.symm.trans (add_zero _).symm))
  exact l.1 (add_right_cancel h).symm

theorem Far.swap {s t : RingSite N} (h : Far s t) : Far t s :=
  ⟨h.1.symm,fun e => h.2 (near_symm e)⟩

theorem Far.comm {s t : RingSite N} (h : Far s t) (u v : List (Edge E)) :
    Commute (spell s u) (spell t v) := commute_spell h.1 (fun e => (h.2 e).elim)

abbrev Column (E : Network V) (N : ℕ) := Fin N → List (Edge E)

def part (s : RingSite N) (u : Column E N) (i : Fin N) := spell (s+offset i) (u i)

def column (s : RingSite N) (u : Column E N) := batch (part s u) (List.finRange N)

theorem column_len (s : RingSite N) (u : Column E N) (h : ∀ i, (u i).length ≤ D) :
    len (column s u) ≤ N*D := by
  simpa only [column,List.length_finRange] using batch_bound (f := part s u)
    (fun i => (len_spell _ _).trans (h i)) (List.finRange N)

theorem column_back (s : RingSite N) (u : Column E N) :
    column s (fun i => back (u i)) = (column s u)⁻¹ := by
  unfold column
  rw [← batch_inv (f := part s u) (List.nodup_finRange N)
    (fun i j he => (far_self s he).comm (u i) (u j))]
  unfold part
  simp only [spell_back]

theorem spin_column (k s : RingSite N) (u : Column E N) :
    spin k (column s u) = column (s+k) u := by
  unfold column
  rw [batch_map]
  unfold part
  simp only [spin_spell,add_right_comm s _ k]

theorem column_cube (s : RingSite N) {u v w x y z : Column E N}
    (h : ∀ i, Cube (u i) (v i) (w i) (x i) (y i) (z i)) :
    column s u * column (s+1) v * column s w * column (s+1) x *
      column s y * column (s+1) z = 1 := by
  unfold column
  have nd := List.nodup_finRange N
  have c₁ (i j : Fin N) (e : i ≠ j) : Commute (part s u i) (part (s+1) v j) :=
    (far_cross s e).comm _ _
  rw [batch_mul nd c₁,batch_mul nd,batch_mul nd,batch_mul nd,batch_mul nd]
  · apply List.prod_eq_one
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simpa only [part,add_right_comm s 1] using (h i).place (s+offset i)
  all_goals
    intro i j he
    repeat' first
      | apply Commute.mul_left
      | exact (far_self s he).comm _ _
      | exact (far_cross s he).comm _ _
      | exact (far_self (s+1) he).comm _ _
      | exact (far_cross s he.symm).swap.comm _ _

variable [NeZero N]

theorem next_index (i : Fin N) :
    (i+1 : Fin N).val = i.val+1 ∨ ((i+1 : Fin N).val = 0 ∧ i.val+1 = N) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Fin.val_add_one]
    split
    · rename_i h; subst i; simp
    exact .inl rfl

theorem offset_next (i : Fin N) : offset (i+1) = offset i + 3 := by
  unfold offset
  rcases next_index i with e|⟨e,k⟩
  · rw [e,succ_nsmul]
  rw [e,zero_smul,← succ_nsmul,k,site_period]

theorem cycle_perm : ((List.finRange N).map fun i => i+1).Perm (List.finRange N) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).map
    (show Function.Injective (fun i : Fin N => i+1) from fun _ _ => add_right_cancel))
    (List.nodup_finRange N)).mpr
  intro i
  exact ⟨fun _ => List.mem_finRange i,
    fun _ => List.mem_map.mpr ⟨i-1,List.mem_finRange _,sub_add_cancel _ _⟩⟩

theorem column_cycle (s : RingSite N) (u : Column E N) :
    column (s+3) (fun i => u (i+1)) = column s u := by
  unfold column
  have h := batch_perm (f := part s u) cycle_perm
    (fun i j e => (far_self s e).comm (u i) (u j))
  rw [← h]
  unfold part
  simp only [batch,List.map_map,Function.comp_def,offset_next,← add_assoc,
    add_right_comm s 3]

omit [NeZero N] in
theorem partial_column (s : RingSite N) (u : Column E N) (l : List (Fin N))
    (x y : RingSite N → V) (vx : Valid x) (nd : l.Nodup)
    (h : ∀ i ∈ l, Walk (u i) (x (s+offset i)) (y (s+offset i)))
    (e : ∀ i ∈ l, ∀ a ∈ u i, ∀ j, Near (s+offset i) j → ¬a.has (x j)) :
    ∃ z, Legal (motion _ E) (batch (part s u) l) x z ∧
      (∀ i ∈ l, z (s+offset i) = y (s+offset i)) ∧
      (∀ t, (∀ i ∈ l, t ≠ s+offset i) → z t = x t) := by
  induction l generalizing x with
  | nil => exact ⟨x,by simp,by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have ne (j : Fin N) (hj : j ∈ l) : s+offset j ≠ s+offset i :=
      (far_self s (show j ≠ i by rintro rfl; contradiction)).1
    obtain ⟨p,hp,pi,pj⟩ := edit_path vx (h i (by simp)) (e i (by simp))
    have h' (j : Fin N) (hj : j ∈ l) : Walk (u j) (p (s+offset j)) (y (s+offset j)) := by
      rw [pj _ (ne _ hj)]; exact h _ (List.mem_cons_of_mem _ hj)
    have e' (j : Fin N) (hj : j ∈ l) (a : Edge E) (ha : a ∈ u j)
        (t : RingSite N) (ht : Near (s+offset j) t) : ¬a.has (p t) := by
      rw [pj _ (fun l => offset_far _ j i (l ▸ ht))]
      exact e _ (List.mem_cons_of_mem _ hj) _ ha _ ht
    obtain ⟨z,hz,zi,zj⟩ := ih p (end_valid hp vx) hl h' e'
    rw [batch_cons]
    refine ⟨z,hp.mul hz,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (zj _ (fun _ h => (ne _ h).symm)).trans pi
      exact zi j hj
    intro t ht
    exact (zj _ (fun _ h => ht _ (List.mem_cons_of_mem _ h))).trans (pj _ (ht i (by simp)))

omit [NeZero N] in
theorem column_legal (s : RingSite N) (u : Column E N) (x y : RingSite N → V) (vx : Valid x)
    (h : ∀ i, Walk (u i) (x (s+offset i)) (y (s+offset i)))
    (e : ∀ i, ∀ a ∈ u i, ∀ j, Near (s+offset i) j → ¬a.has (x j))
    (f : ∀ t, (∀ i, t ≠ s+offset i) → y t = x t) :
    Legal (motion _ E) (column s u) x y := by
  obtain ⟨z,hz,zi,zj⟩ := partial_column s u (List.finRange N) x y vx
    (List.nodup_finRange _) (fun i _ => h i) (fun i _ => e i)
  have eq : z = y := by
    ext t
    by_cases k : ∃ i, t = s+offset i
    · obtain ⟨i,rfl⟩ := k; exact zi i (List.mem_finRange i)
    have o (i : Fin N) : t ≠ s+offset i := fun e => k ⟨i,e⟩
    exact (zj _ (fun i _ => o i)).trans (f _ o).symm
  subst y
  exact hz

end

end Sites
end OrientedLatticeShift

/-! Reading a periodic path with successive positive steps in the
three coordinate directions. Its translates have three phases. -/

namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites

noncomputable section

abbrev L := Lattice 3
abbrev X : L := basis 0
abbrev Y : L := basis 1
abbrev Z : L := basis 2
def diag := X+Y+Z

@[simp] theorem diag_val (i : Fin 3) : diag i = 1 := by
  fin_cases i <;> simp [diag,X,Y,Z,basis]

def height (N : ℕ) : L →+ RingSite N where
  toFun g := ((g 0 + g 1 + g 2 : ℤ) : RingSite N)
  map_zero' := by simp
  map_add' g h := by simp; abel

variable {N D : ℕ} {C V : Type} {E : Network V} {R : C → C → Prop}
  {p q r : L} {c : L → C} {i j k : Fin 3}

@[simp] theorem height_step (N : ℕ) (i : Fin 3) : height N (basis i) = 1 := by
  fin_cases i <;> simp [height,basis]

@[simp] theorem height_diag (N : ℕ) : height N diag = 3 := by
  simp only [diag,X,Y,Z,map_add,height_step]
  ring

def drift (n : Fin N) : L := n.val • diag

def Cycle (N : ℕ) (c : L → C) : Prop := ∀ p, c (p + N • diag) = c p

def LegalColor (R : C → C → Prop) (c : L → C) := ∀ p : L, ∀ i : Fin 3, R (c p) (c (p+basis i))

theorem drift_step (n : Fin N) (p a : L) : p+a+drift n = p+drift n+a := add_right_comm _ _ _

variable [NeZero N]

theorem Cycle.shift (e : Cycle N c) (p : L) (n : Fin N) :
    c (p+diag+drift n) = c (p+drift (n+1)) := by
  unfold drift
  rw [add_assoc p diag,← succ_nsmul']
  rcases next_index n with a|⟨a,b⟩
  · rw [a]
  rw [a,b,zero_smul,add_zero,e p]

omit [NeZero N] in
theorem Cycle.comp {V : Type} (e : Cycle N c) (f : C → V) : Cycle N (f ∘ c) :=
  fun p => congrArg f (e p)

def Line (c : L → V) (u : RingSite N → V) (p : L) :=
  ∀ n : Fin N, u (height N p + offset n) = c (p+drift n)

variable {u v : RingSite N → V} {f : L → V}

theorem Line.shift (h : Line f u p) (e : Cycle N f) : Line f u (p+diag) := by
  intro n
  rw [map_add,height_diag,e.shift,← h (n+1),offset_next]; congr 1; abel

theorem Line.back (h : Line f u (p+diag)) (e : Cycle N f) : Line f u p := by
  intro i
  obtain ⟨n,rfl⟩ : ∃ n : Fin N, n+1 = i := ⟨i-1,sub_add_cancel _ _⟩
  rw [offset_next,← e.shift,← h n,map_add,height_diag]
  congr 1; abel

omit [NeZero N] in
theorem pick_offset (i : J) (n : Fin N) :
    pick i n = (i.val : RingSite N) + offset n := by
  simp only [pick,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,offset,nsmul_eq_mul,
    mul_comm _ (3 : RingSite N)]

theorem site_cases (s t : RingSite N) :
    ∃ n : Fin N, t = s+offset n ∨ t = s+1+offset n ∨ t = s+1+1+offset n := by
  obtain ⟨n,h⟩ := repr_site (t-s)
  rw [pick_offset] at h
  have e : t = s + ((lane N (t-s)).val : RingSite N) + offset n := by
    rw [add_assoc,h,add_sub_cancel]
  have l := ZMod.val_lt (lane N (t-s))
  refine ⟨n,?_⟩
  generalize (lane N (t-s)).val = k at l e
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
  · left; simpa using e
  · right; left; simpa using e
  right; right; rw [Nat.cast_ofNat] at e
  rw [add_assoc s 1 1,one_add_one_eq_two,e]

structure Lines (c : L → V) (u : RingSite N → V) (p q r : L) : Prop where
  first : Line c u p
  second : Line c u q
  third : Line c u r

theorem Lines.rotate (h : Lines f u p q r) (e : Cycle N f) :
    Lines f u q r (p+diag) := ⟨h.second,h.third,h.first.shift e⟩

theorem Lines.rotate_back (h : Lines f u q r (p+diag)) (e : Cycle N f) :
    Lines f u p q r := ⟨h.third.back e,h.first,h.second⟩

theorem Lines.split (h : Lines f u p q r)
    (h₁ : height N q = height N p + 1) (h₂ : height N r = height N q + 1)
    (t : RingSite N) :
    ∃ n : Fin N, (t = height N p+offset n ∧ u t = f (p+drift n)) ∨
      (t = height N q+offset n ∧ u t = f (q+drift n)) ∨
      (t = height N r+offset n ∧ u t = f (r+drift n)) := by
  obtain ⟨n,e⟩ := site_cases (height N p) t
  refine ⟨n,?_⟩
  rcases e with rfl|rfl|rfl
  · exact .inl ⟨rfl,h.first _⟩
  · rw [← h₁]; exact .inr (.inl ⟨rfl,h.second _⟩)
  rw [← h₁,← h₂]; exact .inr (.inr ⟨rfl,h.third _⟩)

theorem Lines.unique (h : Lines f u p q r) (g : Lines f v p q r)
    (h₁ : height N q = height N p + 1) (h₂ : height N r = height N q + 1) : u = v := by
  ext t
  obtain ⟨n,e⟩ := h.split h₁ h₂ t
  rcases e with ⟨rfl,l⟩|⟨rfl,l⟩|⟨rfl,l⟩
  · exact l.trans (g.first _).symm
  · exact l.trans (g.second _).symm
  exact l.trans (g.third _).symm

theorem make_lines (f : L → V) (p q r : L)
    (h₁ : height N q = height N p + 1) (h₂ : height N r = height N q + 1) :
    ∃ u : RingSite N → V, Lines f u p q r := by
  choose idx hi using (fun t : RingSite N => repr_site t)
  have eq (i : J) (n : Fin N) : idx (pick i n) = n := by
    apply pick_inj i
    simpa only [lane_pick] using hi (pick i n)
  let base (i : J) := if i = 0 then p else if i = 1 then q else r
  let u (t : RingSite N) := f (base (lane N (t-height N p)) + drift (idx (t-height N p)))
  have read (i : J) (n : Fin N) :
      u (height N p + pick i n) = f (base i + drift n) := by
    simp only [u,add_sub_cancel_left,lane_pick,eq]
  refine ⟨u,⟨?_,?_,?_⟩⟩
  · intro n
    simpa [pick_offset,base] using read 0 n
  · intro n
    rw [h₁,add_assoc]
    have h := read 1 n
    rw [pick_offset,show (1:J).val = 1 by decide,Nat.cast_one] at h
    exact h
  intro n
  rw [h₂,h₁,add_assoc (height N p) 1 1,one_add_one_eq_two,add_assoc]
  have h := read 2 n
  rw [pick_offset,show (2:J).val = 2 by decide,Nat.cast_ofNat] at h
  exact h

def phase (f : L → V) (p : L) (i j : Fin 3) : RingSite N → V :=
  (make_lines (N := N) f p (p+basis i) (p+basis i+basis j) (by simp) (by simp)).choose

theorem phase_reads (f : L → V) (p : L) (i j : Fin 3) :
    Lines f (phase (N := N) f p i j) p (p+basis i) (p+basis i+basis j) :=
  (make_lines f p _ _ (by simp) (by simp)).choose_spec

theorem phase_eq (h : Lines f u p (p+basis i) (p+basis i+basis j)) :
    u = phase f p i j := h.unique (phase_reads _ _ _ _) (by simp) (by simp)

theorem phase_turn (e : Cycle N f) (p : L)
    (sum : basis i+basis j+basis k = diag) :
    phase (N := N) f p i j = phase f (p+basis i) j k := by
  apply phase_eq
  have h := (phase_reads (N := N) f p i j).rotate e
  rw [show p+basis i+basis j+basis k = p+diag by rw [← sum]; abel]
  exact h

theorem phase_diag (e : Cycle N f) (p : L) (i j : Fin 3) :
    phase (N := N) f (p+diag) i j = phase f p i j := by
  symm
  apply phase_eq
  have h := phase_reads (N := N) f p i j
  rw [add_right_comm p diag (basis i),add_right_comm (p+basis i) diag (basis j)]
  exact ⟨h.first.shift e,h.second.shift e,h.third.shift e⟩

omit [NeZero N] in
theorem unique_step (c : L → C) (ok : LegalColor R c) (A : Routes R E D)
    (p : L) (i : Fin 3) (n : Fin N) :
    (A.col ∘ c) (p+drift n) ≠ (A.col ∘ c) (p+basis i+drift n) := by
  rw [drift_step]
  exact A.distinct (ok _ _)

omit [NeZero N] in
theorem line_step (h : Line f u p) (g : Line f u (p+basis i))
    (e : ∀ n : Fin N, f (p+drift n) ≠ f (p+basis i+drift n)) (n : Fin N) :
    u (height N p+offset n) ≠ u (height N p+offset n+1) := by
  rw [h n,add_right_comm (height N p) (offset n) 1,← height_step N i,← map_add,g n]
  exact e n

theorem phase_valid (ok : LegalColor R c) (cy : Cycle N c) (A : Routes R E D) (p : L)
    (sum : basis i+basis j+basis k = diag) :
    Valid (phase (N := N) (A.col ∘ c) p i j) := by
  let u := phase (N := N) (A.col ∘ c) p i j
  have h := phase_reads (N := N) (A.col ∘ c) p i j
  have last : Line (A.col ∘ c) u (p+basis i+basis j+basis k) := by
    rw [show p+basis i+basis j+basis k = p+diag by rw [← sum]; abel]
    exact h.first.shift (cy.comp _)
  have good (s : RingSite N) : u s ≠ u (s+1) := by
    obtain ⟨n,e⟩ := h.split (by simp) (by simp) s
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact line_step h.first h.second (unique_step _ ok A _ _) n
    · exact line_step h.second h.third (unique_step _ ok A _ _) n
    exact line_step h.third last (unique_step _ ok A _ _) n
  rintro s t (rfl|rfl)
  · exact (good t).symm
  exact good s

/-- The canonical transverse state uses the order 0,1,2. -/
def state (A : Routes R E D) (c : L → C) (p : L) : RingSite N → V :=
  phase (A.col ∘ c) p 0 1

theorem valid_state (ok : LegalColor R c) (cy : Cycle N c) (A : Routes R E D) (p : L) :
    Valid (state (N := N) A c p) := phase_valid (k := 2) ok cy A p rfl

def cell (A : Routes R E D) (c : L → C) (p : L) (i j : Fin 3) (n : Fin N) :=
  A.path (c (p+drift n)) (c (p+basis i+drift n)) (c (p+basis j+drift n))
    (c (p+basis i+basis j+drift n))

def swap (A : Routes R E D) (c : L → C) (p : L) (i j : Fin 3) :
    B (RingSite N) E := column (height N p+1) (cell A c p i j)

omit [NeZero N] in
theorem diamond (h : LegalColor R c) (p : L) (i j : Fin 3) (n : Fin N) :
    Diamond R (c (p+drift n)) (c (p+basis i+drift n)) (c (p+basis j+drift n))
      (c (p+basis i+basis j+drift n)) := by
  rw [drift_step n p (basis i),drift_step n p (basis j),
    drift_step n (p+basis i) (basis j),drift_step n p (basis i)]
  refine ⟨h _ _,h _ _,h _ _,?_⟩
  rw [add_right_comm (p+drift n)]; exact h _ _

omit [NeZero N] in
theorem swap_bound (h : LegalColor R c) (A : Routes R E D) (p : L) (i j : Fin 3) :
    len (swap (N := N) A c p i j) ≤ N*D :=
  column_len _ _ (fun n => A.bound (diamond h p i j n))

omit [NeZero N] in
theorem swap_inv (h : LegalColor R c) (A : Routes R E D) (p : L) (i j : Fin 3) :
    swap (N := N) A c p j i = (swap A c p i j)⁻¹ := by
  unfold swap
  rw [← column_back]
  congr 1
  funext n
  unfold cell
  rw [add_right_comm p (basis j) (basis i)]
  exact A.rev (diamond h p i j n)

theorem swap_diag (cy : Cycle N c) (A : Routes R E D) (p : L) (i j : Fin 3) :
    swap (N := N) A c (p+diag) i j = swap A c p i j := by
  have e : cell (N := N) A c (p+diag) i j = fun n => cell A c p i j (n+1) := by
    funext n
    unfold cell
    rw [add_right_comm p diag (basis i),add_right_comm p diag (basis j),
      add_right_comm (p+basis i) diag (basis j),cy.shift,cy.shift,cy.shift,cy.shift]
  rw [swap,swap,e,map_add,height_diag,add_right_comm (height N p) 3,column_cycle]

theorem swap_legal (h : LegalColor R c) (cy : Cycle N c) (A : Routes R E D) (p : L)
    (sum : basis i+basis j+basis k = diag) :
    Legal (motion _ E) (swap (N := N) A c p i j)
      (phase (A.col ∘ c) p i j) (phase (A.col ∘ c) p j i) := by
  have b := phase_reads (N := N) (A.col ∘ c) p i j
  have d := phase_reads (N := N) (A.col ∘ c) p j i
  have e := b.second
  have f := d.second
  have g := b.third
  have a := d.third
  rw [add_right_comm p (basis j)] at a
  unfold Line at e f g a
  simp only [map_add,height_step] at e f g a
  apply column_legal _ _ _ _ (phase_valid h cy A p sum)
  · intro n
    rw [e n,f n]; exact A.walk (diamond h p i j n)
  · intro n r hr t ht
    obtain ⟨l,q⟩ := A.avoids (diamond h p i j n) r hr
    rcases ht with ht|rfl
    · have eq : t = height N p+offset n := by
        rw [add_right_comm (height N p) 1] at ht
        exact (add_right_cancel ht).symm
      rw [eq,b.first n]
      exact l
    rw [add_right_comm _ (offset n) 1,g n]
    exact q
  intro t ht
  obtain ⟨n,hs⟩ := site_cases (height N p) t
  rcases hs with rfl|rfl|rfl
  · exact (d.first n).trans (b.first n).symm
  · exact (ht n rfl).elim
  exact (a n).trans (g n).symm

end

end Ribbon
end OrientedLatticeShift

/-! The two-step motion along each transverse generator.
One triangular relation telescopes. The other is a row of cubes. -/

namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites

noncomputable section

variable {N D : ℕ} {C V : Type} {E : Network V} {R : C → C → Prop}
  {p q r : L} {c : L → C} {i j k : Fin 3}

theorem cube_row (h : LegalColor R c) (A : Routes R E D) (p : L) (i j k : Fin 3) :
    swap (N := N) A c p i j * swap A c (p+basis j) i k *
      swap A c p j k * swap A c (p+basis k) j i *
      swap A c p k i * swap A c (p+basis i) k j = 1 := by
  unfold swap
  simp only [map_add,height_step]
  apply column_cube
  intro n
  have l (q : L) (m : Fin 3) : R (c (q+drift n)) (c (q+basis m+drift n)) := by
    rw [drift_step]; exact h _ _
  have b : Box R (c (p+drift n)) (c (p+basis i+drift n)) (c (p+basis j+drift n))
      (c (p+basis k+drift n)) (c (p+basis i+basis j+drift n))
      (c (p+basis i+basis k+drift n)) (c (p+basis j+basis k+drift n))
      (c (p+basis i+basis j+basis k+drift n)) := by
    refine ⟨l _ _,l _ _,l _ _,l _ _,?_,l _ _,?_,l _ _,?_,l _ _,?_,?_⟩
    · rw [add_right_comm p (basis i) (basis j)]; exact l _ _
    · rw [add_right_comm p (basis i) (basis k)]; exact l _ _
    · rw [add_right_comm p (basis j) (basis k)]; exact l _ _
    · rw [add_right_comm (p+basis i) (basis j) (basis k)]; exact l _ _
    rw [add_right_comm p (basis i) (basis j),add_right_comm (p+basis j) (basis i) (basis k)]
    exact l _ _
  unfold cell
  rw [add_right_comm p (basis j) (basis i),add_right_comm p (basis k) (basis j),
    add_right_comm p (basis k) (basis i),
    show p+basis j+basis k+basis i=p+basis i+basis j+basis k by abel,
    show p+basis i+basis k+basis j=p+basis i+basis j+basis k by abel]
  exact A.cube b

/-- A translate in each coordinate moves one step from the end of
each block of three to the beginning. -/
def east (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  swap A c (p+X+Y) 2 0 * swap A c (p+X) 1 0

def north (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  swap A c p 0 1 * swap A c (p+X+Y) 2 1

def westDown (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  swap A c (p+X) 1 2 * swap A c p 0 2

theorem east_bound (h : LegalColor R c) (A : Routes R E D) (p : L) :
    len (east (N := N) A c p) ≤ 2*N*D := by
  unfold east
  rw [Nat.mul_assoc 2 N D,two_mul]
  exact (len_mul _ _).trans (Nat.add_le_add (swap_bound h _ _ _ _) (swap_bound h _ _ _ _))

theorem north_bound (h : LegalColor R c) (A : Routes R E D) (p : L) :
    len (north (N := N) A c p) ≤ 2*N*D := by
  unfold north
  rw [Nat.mul_assoc 2 N D,two_mul]
  exact (len_mul _ _).trans (Nat.add_le_add (swap_bound h _ _ _ _) (swap_bound h _ _ _ _))

theorem westDown_bound (h : LegalColor R c) (A : Routes R E D) (p : L) :
    len (westDown (N := N) A c p) ≤ 2*N*D := by
  unfold westDown
  rw [Nat.mul_assoc 2 N D,two_mul]
  exact (len_mul _ _).trans (Nat.add_le_add (swap_bound h _ _ _ _) (swap_bound h _ _ _ _))

theorem triangle (h : LegalColor R c) (A : Routes R E D) (p : L) :
    east (N := N) A c p * north A c (p+X) * westDown A c (p+X+Y) = 1 := by
  unfold east north westDown
  rw [add_right_comm (p+X) X Y,swap_inv h A _ 0 1,swap_inv h A _ 1 2,swap_inv h A _ 0 2]
  simp [mul_assoc]

variable [NeZero N]

theorem flat (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    east (N := N) A c p * north A c (p+X) = north A c p * east A c (p+Y) := by
  suffices e' : (east (N := N) A c p * north A c (p+X)) * westDown A c (p+X+Y) =
      (north A c p * east A c (p+Y)) * westDown A c (p+X+Y) from mul_right_cancel e'
  rw [triangle h]
  have a := cube_row (N := N) h A (p+X+Y) 2 1 0
  have eq : p+X+Y+basis 2 = p+diag := by unfold diag Z; abel
  rw [eq,swap_diag e] at a
  symm
  unfold east north westDown
  rw [add_right_comm p Y X]
  have a' := mul_eq_one_comm.mp a
  simpa only [X,Y,← mul_assoc] using a'

theorem east_legal (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    Legal (motion _ E) (east (N := N) A c p) (state A c p) (state A c (p+X)) := by
  have f := e.comp A.col
  have l := swap_legal (i := 2) (j := 0) (k := 1) h e A (p+X+Y)
    (show Z+X+Y = diag by unfold diag; abel)
  have m := swap_legal (i := 1) (j := 0) (k := 2) h e A (p+X)
    (show Y+X+Z = diag by unfold diag; abel)
  unfold state
  rw [phase_turn (i := 0) (j := 1) (k := 2) f p rfl,
    phase_turn (i := 1) (j := 2) (k := 0) f (p+X) (show Y+Z+X=diag by unfold diag; abel)]
  rw [phase_turn (i := 1) (j := 0) (k := 2) f (p+X)
    (show Y+X+Z=diag by unfold diag; abel)] at m
  exact l.mul m

theorem north_legal (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    Legal (motion _ E) (north (N := N) A c p) (state A c p) (state A c (p+Y)) := by
  have f := e.comp A.col
  have l := swap_legal (i := 0) (j := 1) (k := 2) h e A p rfl
  have m := swap_legal (i := 2) (j := 1) (k := 0) h e A (p+X+Y)
    (show Z+Y+X=diag by unfold diag; abel)
  rw [phase_turn (i := 1) (j := 0) (k := 2) f p (show Y+X+Z=diag by unfold diag; abel),
    phase_turn (i := 0) (j := 2) (k := 1) f (p+Y) (show X+Z+Y=diag by unfold diag; abel),
    add_right_comm p (basis 1) (basis 0)] at l
  unfold state
  rw [phase_turn (i := 0) (j := 1) (k := 2) f (p+Y) rfl,add_right_comm p Y (basis 0)]
  exact l.mul m

theorem east_diag (e : Cycle N c) (A : Routes R E D) (p : L) :
    east (N := N) A c (p+diag) = east A c p := by
  unfold east
  rw [add_right_comm p diag X,add_right_comm (p+X) diag Y,swap_diag e,swap_diag e]

theorem north_diag (e : Cycle N c) (A : Routes R E D) (p : L) :
    north (N := N) A c (p+diag) = north A c p := by
  unfold north
  rw [add_right_comm p diag X,add_right_comm (p+X) diag Y,swap_diag e,swap_diag e]

theorem state_diag (e : Cycle N c) (A : Routes R E D) (p : L) :
    state (N := N) A c (p+diag) = state A c p :=
  phase_diag (e.comp A.col) p 0 1

omit [NeZero N] in
theorem swap_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) (i j : Fin 3) :
    swap (N := N) A b (p+g) i j = spin (height N g) (swap A c p i j) := by
  rw [swap,swap,spin_column,map_add,add_right_comm _ 1]
  congr 1
  funext n
  simp only [cell,add_right_comm _ g (basis i),add_right_comm _ g (basis j),
    add_right_comm _ g (drift n),h]

omit [NeZero N] in
theorem east_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) : east (N := N) A b (p+g) = spin (height N g) (east A c p) := by
  unfold east
  rw [add_right_comm p g X,add_right_comm (p+X) g Y,map_mul,swap_translate A g h,swap_translate A g h]

omit [NeZero N] in
theorem north_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) : north (N := N) A b (p+g) = spin (height N g) (north A c p) := by
  unfold north
  rw [add_right_comm p g X,add_right_comm (p+X) g Y,map_mul,swap_translate A g h,swap_translate A g h]

omit [NeZero N] in
theorem line_translate {b : L → V} {u : RingSite N → V} {f : L → V}
    (g : L) (h : ∀ p, b (p+g) = f p) (l : Line f u p) :
    Line b (roll (height N g) u) (p+g) := by
  intro n
  rw [roll,map_add,add_right_comm _ (height N g),add_sub_cancel_right,l n,
    add_right_comm p g,h]

theorem state_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) : state (N := N) A b (p+g) = roll (height N g) (state A c p) := by
  have l := phase_reads (N := N) (A.col ∘ c) p 0 1
  have e (p : L) : (A.col ∘ b) (p+g) = (A.col ∘ c) p := congrArg _ (h p)
  symm
  apply phase_eq
  rw [add_right_comm p g (basis 0),add_right_comm (p+basis 0) g (basis 1)]
  exact ⟨line_translate g e l.first,line_translate g e l.second,line_translate g e l.third⟩

end

end Ribbon
end OrientedLatticeShift

/-! Integration of the two transverse edge labels. A potential on the
integer grid is obtained by solving the horizontal and vertical
recurrences. Its value is constant on translates of the diagonal. -/

namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites

noncomputable section

section Grid
variable {G' : Type} [Group G']

def forwards (f : ℤ → G') : ℕ → G'
  | 0 => 1
  | n+1 => forwards f n * f n

def integrate (f : ℤ → G') : ℤ → G'
  | .ofNat n => forwards f n
  | .negSucc n => forwards (fun j => (f (-j-1))⁻¹) (n+1)

@[simp] theorem integrate_zero (f : ℤ → G') : integrate f 0 = 1 := rfl

theorem integrate_step (f : ℤ → G') (m : ℤ) :
    integrate f (m+1) = integrate f m * f m := by
  cases m with
  | ofNat n => rfl
  | negSucc n =>
    have he : Int.negSucc n + 1 = -(n : ℤ) := by omega
    rw [he]
    have eq : integrate f (-(n : ℤ)) = forwards (fun j => (f (-j-1))⁻¹) n := by
      cases n <;> rfl
    rw [eq,integrate,forwards,show -(n:ℤ)-1 = Int.negSucc n by omega,
      inv_mul_cancel_right]

theorem all_int {P : ℤ → Prop} (h : ∀ n, P n ↔ P (n+1)) (b : ℤ) (e : P b) (m : ℤ) :
    P m := by
  refine Int.inductionOn' m b e (fun k _ => (h k).mp) ?_
  intro k _ q
  exact (h (k-1)).mpr (by rwa [sub_add_cancel])

def grid (f g : ℤ → ℤ → G') (x y : ℤ) := integrate (fun t => f t 0) x * integrate (g x) y

theorem grid_up (f g : ℤ → ℤ → G') (x y : ℤ) :
    grid f g x (y+1) = grid f g x y * g x y := by
  rw [grid,grid,integrate_step,mul_assoc]

theorem grid_right {f g : ℤ → ℤ → G'}
    (h : ∀ x y, f x y * g (x+1) y = g x y * f x (y+1)) (x y : ℤ) :
    grid f g (x+1) y = grid f g x y * f x y := by
  refine all_int (P := fun t => grid f g (x+1) t = grid f g x t * f x t) ?_ 0 ?_ y
  · intro k
    rw [grid_up,grid_up,mul_assoc,← h,← mul_assoc,mul_left_inj]
  simp [grid,integrate_step]

end Grid

def u₁ (p : L) := p 0 - p 2
def u₂ (p : L) := p 1 - p 2
def point (a b : ℤ) : L := a • X + b • Y

@[simp] theorem u₁_add (p q : L) : u₁ (p+q) = u₁ p + u₁ q := by simp [u₁]; omega
@[simp] theorem u₂_add (p q : L) : u₂ (p+q) = u₂ p + u₂ q := by simp [u₂]; omega
@[simp] theorem u₁_sub (p q : L) : u₁ (p-q) = u₁ p - u₁ q := by simp [u₁]; omega
@[simp] theorem u₂_sub (p q : L) : u₂ (p-q) = u₂ p - u₂ q := by simp [u₂]; omega
@[simp] theorem u₁_X : u₁ X = 1 := rfl
@[simp] theorem u₂_X : u₂ X = 0 := rfl
@[simp] theorem u₁_Y : u₁ Y = 0 := rfl
@[simp] theorem u₂_Y : u₂ Y = 1 := rfl
@[simp] theorem u₁_Z : u₁ Z = -1 := rfl
@[simp] theorem u₂_Z : u₂ Z = -1 := rfl
@[simp] theorem u₁_diag : u₁ diag = 0 := by simp [u₁]
@[simp] theorem u₂_diag : u₂ diag = 0 := by simp [u₂]
@[simp] theorem point_right (a b : ℤ) : point (a+1) b = point a b + X := by
  simp only [point,add_smul,one_smul]; abel
@[simp] theorem point_up (a b : ℤ) : point a (b+1) = point a b + Y := by
  simp only [point,add_smul,one_smul]; abel
@[simp] theorem u₁_point (a b : ℤ) : u₁ (point a b) = a := by simp [point,u₁,X,Y,basis]
@[simp] theorem u₂_point (a b : ℤ) : u₂ (point a b) = b := by simp [point,u₂,X,Y,basis]

theorem recover (p : L) : point (u₁ p) (u₂ p) + p 2 • diag = p := by
  ext i
  fin_cases i <;> simp [u₁,u₂,point,X,Y,basis]

theorem along_diag {A : Type} {f : L → A} (h : ∀ p, f (p+diag) = f p) (p : L) :
    f (point (u₁ p) (u₂ p)) = f p := by
  let q := point (u₁ p) (u₂ p)
  have l (n : ℤ) : f (q+n • diag) = f q := by
    refine all_int (P := fun t => f (q+t • diag) = f q) ?_ 0 (by simp) n
    intro t
    rw [add_smul,one_smul,← add_assoc,h]
  have := l (p 2)
  unfold q at this
  rw [recover] at this
  exact this.symm

theorem all_points {P : L → Prop} (h : P 0)
    (e : ∀ p, P p ↔ P (p+X)) (f : ∀ p, P p ↔ P (p+Y)) (g : ∀ p, P p ↔ P (p+diag))
    (p : L) : P p := by
  rw [← along_diag (f := P) (fun q => propext (g q).symm) p]
  apply all_int (P := fun t => P (point (u₁ p) t)) (fun t => by rw [point_up,← f]) 0
  apply all_int (P := fun t => P (point t 0)) (fun t => by rw [point_right,← e]) 0
  simpa [point] using h

variable {N D : ℕ} {C V : Type} {E : Network V} {R : C → C → Prop}
  {c b : L → C}

def potential (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  grid (fun x y => east A c (point x y)) (fun x y => north A c (point x y)) (u₁ p) (u₂ p)

@[simp] theorem pot_zero (A : Routes R E D) (c : L → C) : potential (N := N) A c 0 = 1 := by
  simp [potential,u₁,u₂,grid]

@[simp] theorem pot_diag (A : Routes R E D) (c : L → C) (p : L) :
    potential (N := N) A c (p+diag) = potential A c p := by simp [potential]

variable [NeZero N]

theorem pot_east (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    potential (N := N) A c (p+X) = potential A c p * east A c p := by
  unfold potential
  rw [u₁_add,u₂_add,u₁_X,u₂_X,add_zero,grid_right]
  · rw [along_diag (east_diag e A) p]
  intro a b
  rw [point_right,point_up]
  exact flat h e A _

theorem pot_north (e : Cycle N c) (A : Routes R E D) (p : L) :
    potential (N := N) A c (p+Y) = potential A c p * north A c p := by
  unfold potential
  rw [u₁_add,u₂_add,u₁_Y,u₂_Y,add_zero,grid_up,along_diag (north_diag e A) p]

theorem pot_westDown (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    potential (N := N) A c (p+Z) = potential A c p * westDown A c p := by
  let q := p-X-Y
  have f : q+X+Y = p := by unfold q; abel
  have l : q+diag = p+Z := by unfold diag q; abel
  have eq : potential (N := N) A c (q+X+Y) * westDown A c (q+X+Y) = potential A c q := by
    rw [pot_north e,pot_east h e,mul_assoc,mul_assoc,← mul_assoc (east A c q),triangle h,mul_one]
  rw [f,← pot_diag A c q,l] at eq
  exact eq.symm

theorem pot_bound (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D)
    (i : Fin 3) (m : ℕ) : len (potential (N := N) A c (m • basis i)) ≤ m*(2*N*D) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,Nat.succ_mul m]
    fin_cases i
    · change len (potential (N := N) A c (m • X + X)) ≤ _
      rw [pot_east h e]; exact (len_mul _ _).trans (Nat.add_le_add ih (east_bound h _ _))
    · change len (potential (N := N) A c (m • Y + Y)) ≤ _
      rw [pot_north e]; exact (len_mul _ _).trans (Nat.add_le_add ih (north_bound h _ _))
    change len (potential (N := N) A c (m • Z + Z)) ≤ _
    rw [pot_westDown h e]
    exact (len_mul _ _).trans (Nat.add_le_add ih (westDown_bound h _ _))

theorem legal_extend {K S : Type} [Alphabet K] {M : Motion K S} {g k : G K}
    {x y z : S} (p : Legal M k y z) : Legal M g x y ↔ Legal M (g*k) x z := by
  exact ⟨fun h => h.mul p,fun h => by simpa using h.mul p.inv⟩

theorem pot_legal (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    Legal (motion _ E) (potential (N := N) A c p) (state A c 0) (state A c p) := by
  refine all_points (P := fun q => Legal (motion _ E) (potential (N := N) A c q)
    (state A c 0) (state A c q)) (by simp) ?_ ?_ ?_ p
  · intro q; rw [pot_east h e]; exact legal_extend (east_legal h e _ _)
  · intro q; rw [pot_north e]; exact legal_extend (north_legal h e _ _)
  intro q; rw [pot_diag,state_diag e]

theorem pot_translate (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D)
    (g : L) (s : ∀ q, b (q+g) = c q) (p : L) :
    potential (N := N) A b (p+g) = potential A b g * spin (height N g) (potential A c p) := by
  have inv (q : L) : b q = c (q-g) := by simpa using s (q-g)
  have h' : LegalColor R b := by
    intro q i
    rw [inv,inv,add_sub_right_comm]; exact h _ _
  have e' : Cycle N b := by
    intro q
    rw [inv,inv,add_sub_right_comm,e _]
  refine all_points (P := fun p => potential (N := N) A b (p+g) =
    potential A b g * spin (height N g) (potential A c p)) (by simp) ?_ ?_ ?_ p
  · intro q
    rw [add_right_comm q X g,pot_east h' e',pot_east h e,map_mul,
      east_translate A g s,← mul_assoc,mul_left_inj]
  · intro q
    rw [add_right_comm q Y g,pot_north e',pot_north e,map_mul,
      north_translate A g s,← mul_assoc,mul_left_inj]
  intro q; rw [add_right_comm q diag g,pot_diag,pot_diag]

end

end Ribbon
end OrientedLatticeShift

/-! Paths changing one coordinate at a time in a finite product.
A transition is computed at any parameter safe for that coordinate.
A common safe parameter for a pair gives the square relation. -/

namespace OrientedLatticeShift
namespace Charts

noncomputable section

variable {I A P K : Type} [Group K]
  {x y z : I → A} {i j : I} {S T : A → Prop} {g h : K}

def In (S : A → Prop) (x : I → A) : Prop := ∀ i, S (x i)
def Apart (i : I) (x y : I → A) : Prop := ∀ j, j ≠ i → x j = y j

structure Chart (I A P K : Type) [Group K] where
  read : (I → A) → P → K
  safe : I → P → Prop
  common : ∀ i j, ∃ p, safe i p ∧ safe j p

variable {C : Chart I A P K}

def Chart.gap (C : Chart I A P K) (p : P) (x y : I → A) := C.read x p * (C.read y p)⁻¹

def Chart.step (C : Chart I A P K) (i : I) (x y : I → A) := C.gap (C.common i i).choose x y

def Flat (C : Chart I A P K) (S : A → Prop) : Prop :=
  ∀ {x y : I → A} {i}, In S x → In S y → Apart i x y →
    ∀ p, C.safe i p → C.step i x y = C.gap p x y

theorem Flat.triangle (hf : Flat C S) (hx : In S x) (hy : In S y) (hz : In S z)
    (e : Apart i x y) (f : Apart i y z) :
    C.step i x y * C.step i y z = C.step i x z := by
  obtain ⟨p,hp,_⟩ := C.common i i
  have l : Apart i x z := fun j ne => (e j ne).trans (f j ne)
  rw [hf hx hy e p hp,hf hy hz f p hp,hf hx hz l p hp]
  simp [Chart.gap,mul_assoc]

theorem Flat.square {t : I → A} (hf : Flat C S) (hx : In S x) (hy : In S y)
    (hz : In S z) (ht : In S t) (e : Apart i x y) (f : Apart j y t)
    (l : Apart j x z) (m : Apart i z t) :
    C.step i x y * C.step j y t = C.step j x z * C.step i z t := by
  obtain ⟨p,hi,hj⟩ := C.common i j
  rw [hf hx hy e p hi,hf hy ht f p hj,hf hx hz l p hj,hf hz ht m p hi]
  simp [Chart.gap,mul_assoc]

inductive Path (C : Chart I A P K) (S : A → Prop) : (I → A) → (I → A) → K → Prop
  | nil {x : I → A} (e : In S x) : Path C S x x 1
  | cons {x y z : I → A} {g : K} (i : I) (e : In S x) (d : Apart i x y)
      (r : Path C S y z g) : Path C S x z (C.step i x y * g)

theorem Path.start (p : Path C S x y g) : In S x := by cases p <;> assumption

theorem Path.finish (p : Path C S x y g) : In S y := by
  induction p with
  | nil e => exact e
  | cons _ _ _ _ ih => exact ih

theorem Path.join (p : Path C S x y g) (q : Path C S y z h) : Path C S x z (g*h) := by
  induction p with
  | nil => rw [one_mul]; exact q
  | cons i e l _ ih => rw [mul_assoc]; exact .cons i e l (ih q)

theorem Path.widen (p : Path C S x y g) (e : ∀ a, S a → T a) : Path C T x y g := by
  induction p with
  | nil k => exact .nil (fun i => e _ (k i))
  | cons i k l _ ih => exact .cons i (fun j => e _ (k j)) l ih

open Classical in
def set (x y : I → A) (i : I) : I → A := fun j => if j = i then y i else x j

theorem set_ok (hx : In S x) (hy : In S y) (i : I) : In S (set x y i) := by
  intro j
  unfold set; split
  · exact hy _
  exact hx _

theorem set_apart (x y : I → A) (i : I) : Apart i x (set x y i) := by
  intro j h; simp [set,h]

theorem set_equal (e : Apart i x y) (z : I → A) : set x z i = set y z i := by
  funext j
  by_cases f : j = i
  · simp [set,f]
  simp [set,f,e j f]

theorem set_other (e : Apart i x y) (z : I → A) (j : I) : Apart i (set x z j) (set y z j) := by
  intro k h
  simp [set,e k h]

def takePath (C : Chart I A P K) (z : I → A) : List I → (I → A) → K
  | [], _ => 1
  | j::l, x => C.step j x (set x z j) * takePath C z l (set x z j)

theorem takePath_path (C : Chart I A P K) (hz : In S z) (l : List I) (hx : In S x)
    (e : ∀ i, i ∉ l → x i = z i) : Path C S x z (takePath C z l x) := by
  induction l generalizing x with
  | nil =>
    have eq : x = z := funext fun i => e i (by simp)
    subst z
    exact .nil hx
  | cons i l ih =>
    refine .cons i hx (set_apart x z i) (ih (set_ok hx hz _) ?_)
    intro j hj
    by_cases ne : j = i
    · simp [set,ne]
    simp [set,ne,e j (by simp [ne,hj])]

theorem Flat.telescope (hf : Flat C S) (hz : In S z) (l : List I) (hi : i ∈ l)
    (hx : In S x) (hy : In S y) (e : Apart i x y) :
    takePath C z l x = C.step i x y * takePath C z l y := by
  induction l generalizing x y with
  | nil => contradiction
  | cons j l ih =>
    rw [takePath,takePath]
    have h := set_ok hy hz j
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [set_equal e z,← mul_assoc,hf.triangle hx hy h e (set_apart _ _ _)]
    have k := set_ok hx hz j
    have s := set_other e z j
    rw [ih hi k h s,← mul_assoc,← mul_assoc,← hf.square hx hy k h e
      (set_apart _ _ _) (set_apart _ _ _) s]

variable [Fintype I]

theorem connect (C : Chart I A P K) (hx : In S x) (hy : In S y) : ∃ g, Path C S x y g :=
  ⟨_,takePath_path C hy Finset.univ.toList hx (fun i h => (h (by simp)).elim)⟩

theorem Path.eval (p : Path C S x y g) (hf : Flat C S) (hz : In S z) :
    takePath C z Finset.univ.toList x = g * takePath C z Finset.univ.toList y := by
  induction p with
  | nil => simp
  | cons i e l p ih =>
    rw [hf.telescope hz _ (i := i) (by simp) e p.start l,ih,mul_assoc]

theorem Path.unique (p : Path C S x y g) (q : Path C S x y h) (hf : Flat C S) : g = h :=
  mul_right_cancel ((p.eval hf p.start).symm.trans (q.eval hf p.start))

def const (I : Type) (a : A) : I → A := fun _ => a

def direct (C : Chart I A P K) (a b : A) :=
  takePath C (const I b) Finset.univ.toList (const I a)

theorem direct_path (C : Chart I A P K) {a b : A} (ha : S a) (hb : S b) :
    Path C S (const I a) (const I b) (direct C a b) :=
  takePath_path C (fun _ => hb) _ (fun _ => ha) (fun _ h => (h (by simp)).elim)

theorem direct_join {a b c : A} (hf : Flat C S) (ha : S a) (hb : S b) (hc : S c) :
    direct C a b * direct C b c = direct C a c :=
  ((direct_path C ha hb).join (direct_path C hb hc)).unique (direct_path C ha hc) hf

/-- Allowed palettes can be mixed pointwise. A fresh palette can always
be chosen for a comparison involving up to four of the input labels. -/
structure Mixing (A : Type) where
  pair : A → A → Prop
  refl : ∀ a, pair a a
  symm : ∀ {a b}, pair a b → pair b a
  hub : ∀ a b c d, ∃ z, pair a z ∧ pair b z ∧ pair c z ∧ pair d z

def Mixing.clique (M : Mixing A) (S : A → Prop) : Prop := ∀ a b, S a → S b → M.pair a b

def Compatible (M : Mixing A) (C : Chart I A P K) :=
  ∀ S, M.clique S → Flat C S

variable {M : Mixing A} {a b c : A}

def Pair (a b : A) (x : A) := x = a ∨ x = b

theorem pair_ok (h : M.pair a b) : M.clique (Pair a b) := by
  rintro _ _ (rfl|rfl) (rfl|rfl)
  · exact M.refl _
  · exact h
  · exact M.symm h
  exact M.refl _

theorem Compatible.triple (hf : Compatible M C)
    (ab : M.pair a b) (bc : M.pair b c) (ac : M.pair a c) :
    direct C a b * direct C b c = direct C a c := by
  let S (x : A) := x=a ∨ x=b ∨ x=c
  have ok : M.clique S := by
    rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;>
      first | exact M.refl _ | assumption | apply M.symm; assumption
  exact direct_join (hf S ok) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))

theorem Compatible.cancel (hf : Compatible M C) (ab : M.pair a b) :
    direct C a b * direct C b a = 1 := by
  have k : Flat C (Pair a b) := hf _ (pair_ok ab)
  rw [hf.triple ab (M.symm ab) (M.refl a)]
  exact (direct_path C (S := Pair a b) (.inl rfl) (.inl rfl)).unique
    (.nil (fun _ => .inl rfl)) k

def bridge (M : Mixing A) (C : Chart I A P K) (a b : A) :=
  let z := (M.hub a b a b).choose
  direct C a z * direct C z b

theorem Compatible.bridge_eq (hf : Compatible M C) (ac : M.pair a c) (bc : M.pair b c) :
    bridge M C a b = direct C a c * direct C c b := by
  let z := (M.hub a b a b).choose
  have az : M.pair a z := (M.hub a b a b).choose_spec.1
  have bz : M.pair b z := (M.hub a b a b).choose_spec.2.1
  obtain ⟨w,aw,bw,cw,zw⟩ := M.hub a b c z
  change direct C a z * direct C z b = _
  rw [← hf.triple aw (M.symm zw) az,← hf.triple zw (M.symm bw) (M.symm bz),
    ← hf.triple aw (M.symm cw) ac,← hf.triple cw (M.symm bw) (M.symm bc)]
  rw [mul_assoc,mul_assoc (direct C a w) (direct C w c),
    ← mul_assoc (direct C w z),← mul_assoc (direct C w c),
    hf.cancel (M.symm zw),hf.cancel (M.symm cw)]

theorem Compatible.join (hf : Compatible M C) (a b c : A) :
    bridge M C a b * bridge M C b c = bridge M C a c := by
  obtain ⟨z,az,bz,cz,_⟩ := M.hub a b c a
  rw [hf.bridge_eq az bz,hf.bridge_eq bz cz,hf.bridge_eq az cz,
    mul_assoc,← mul_assoc (direct C z b),hf.cancel (M.symm bz),one_mul]

theorem Compatible.one (hf : Compatible M C) (a : A) : bridge M C a a = 1 :=
  mul_left_cancel ((hf.join a a a).trans (mul_one _).symm)

end

end Charts
end OrientedLatticeShift

/-! Periodic inputs. At each transverse residue one may choose a separate
phase of a periodic input. Five disjoint three-color palettes suffice to
compare inputs while keeping the local separation rules valid. -/

namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites Grid Coding Energy Charts

noncomputable section

variable {N k D : ℕ} {V : Type} {E : Network V} {R : Fin k → Fin k → Prop}

abbrev Index (N : ℕ) := ZMod N × ZMod N
abbrev Label (N : ℕ) := Fin 5 × (Fin 3 → ZMod N)
abbrev Field (N : ℕ) := Index N → Label N

def mix (N : ℕ) : Mixing (Label N) where
  pair a b := a=b ∨ a.1 ≠ b.1
  refl _ := .inl rfl
  symm h := h.imp Eq.symm Ne.symm
  hub a b c d := by
    have e : ∀ i j k l : Fin 5, ∃ t : Fin 5, i ≠ t ∧ j ≠ t ∧ k ≠ t ∧ l ≠ t := by decide
    obtain ⟨t,ha,hb,hc,hd⟩ := e a.1 b.1 c.1 d.1
    exact ⟨(t,0),.inr ha,.inr hb,.inr hc,.inr hd⟩

def index (N : ℕ) : L →+ Index N where
  toFun p := ((u₁ p : ZMod N),(u₂ p : ZMod N))
  map_zero' := by simp [u₁,u₂]
  map_add' p q := by ext <;> simp

@[simp] theorem index_diag (N : ℕ) : index N diag = 0 := by
  change ((u₁ diag : ZMod N),(u₂ diag : ZMod N)) = 0
  simp

def translateLabel (g : L) (a : Label N) : Label N :=
  (a.1,fun i => a.2 i + (g i : ZMod N))

theorem translate_plus (g h : L) (a : Label N) :
    translateLabel g (translateLabel h a) = translateLabel (g+h) a := by
  simp [translateLabel,add_assoc,add_comm]

theorem translate_period (p : L) (a : Label N) : translateLabel (N • p) a = a := by
  ext i <;> simp [translateLabel]

theorem translate_pair {a b : Label N} (g : L) (h : (mix N).pair a b) :
    (mix N).pair (translateLabel g a) (translateLabel g b) := by
  rcases h with rfl|h
  · exact .inl rfl
  exact .inr h

def moveField (g : L) (x : Field N) : Field N :=
  fun i => translateLabel g (x (i-index N g))

def tint (i : Fin 5) (v : Fin 16) : Fin 16 := ⟨3*i.val + v.val % 3,by omega⟩

theorem tint_palette {i j : Fin 5} {u v : Fin 16} (h : tint i u = tint j v) : i = j := by
  have e := congrArg Fin.val h
  simp only [tint] at e
  apply Fin.ext; omega

def shade (s p : L) (a : Label N) : Fin 16 :=
  let j := axis 0 s
  wave N (s j).natAbs (p j - (a.2 j).val)

theorem small_shade (s p : L) (a : Label N) : (shade s p a).val < 3 := by
  simp only [shade,wave]
  split_ifs <;> decide

def ink (s p : L) (a : Label N) := tint a.1 (shade s p a)

def input (x : Field N) : Raw 3 := fun s p => ink s p (x (index N p))

theorem proper_input {S : Label N → Prop} {x : Field N} (hs : (mix N).clique S)
    (hx : Charts.In S x) {r : ℕ} (hr : 2*r ≤ N) : Proper r (input x) := by
  intro s h hb p e
  let a := x (index N p)
  let b := x (index N (p+s))
  have et : tint a.1 (shade s p a) = tint b.1 (shade s (p+s) b) := e
  have eq : a = b := (hs a b (hx _) (hx _)).resolve_right (not_not.mpr (tint_palette et))
  rw [← eq] at et
  have sv : shade s p a = shade s (p+s) a := by
    have l := congrArg Fin.val et
    simp only [tint] at l
    have := small_shade s p a
    have := small_shade s (p+s) a
    apply Fin.ext; omega
  have hh := δ_le.mp hb (axis 0 s)
  rw [Pi.zero_apply] at hh
  unfold shade at sv
  dsimp only [Pi.add_apply] at sv
  rw [add_sub_right_comm] at sv
  exact wave_ne (axis_nonzero 0 h) (show (2:ℤ)*(s (axis 0 s)).natAbs ≤ (N:ℤ) by omega) _ sv

variable [NeZero N]

theorem ink_residue {a b : Label N} {p q : L} (s : L) (e : a.1 = b.1)
    (h : ∀ j, (p j : ZMod N) - a.2 j = (q j : ZMod N) - b.2 j) :
    ink s p a = ink s q b := by
  have m (j : Fin 3) : (p j - (a.2 j).val) % (N:ℤ) = (q j - (b.2 j).val) % (N:ℤ) := by
    rw [← ZMod.val_intCast,← ZMod.val_intCast,Int.cast_sub,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h]
  simp only [ink,e,shade,wave,m]

theorem input_shift (x : Field N) (g s p : L) :
    input (moveField g x) s (p+g) = input x s p := by
  simp only [input,moveField,map_add,add_sub_cancel_right]
  refine ink_residue s ?_ ?_
  · rfl
  intro j
  simp [translateLabel,add_sub_add_right_eq_sub]

theorem input_diag (x : Field N) (s p : L) :
    input x s (p+N • diag) = input x s p := by
  simp only [input,map_add,map_nsmul,index_diag,smul_zero,add_zero]
  refine ink_residue s ?_ ?_
  · rfl
  intro j; simp

def paint (F : Rule 3 R) (x : Field N) (p : L) := F.run (view p (input x))

theorem paint_shift (F : Rule 3 R) (x : Field N) (g p : L) :
    paint F (moveField g x) (p+g) = paint F x p := by
  unfold paint
  congr 1
  funext s q
  rw [view,view,← add_assoc,input_shift]

theorem paint_cycle (F : Rule 3 R) (x : Field N) : Cycle N (paint F x) := by
  intro p
  unfold paint
  congr 1
  funext s q
  rw [view,view,← add_assoc,input_diag]

omit [NeZero N] in
theorem paint_legal (F : Rule 3 R) {S : Label N → Prop} {x : Field N}
    (hs : (mix N).clique S) (hx : Charts.In S x) (hr : 2*F.guard ≤ N) :
    LegalColor R (paint F x) := by
  intro p i
  have k := F.legal _ ((proper_input hs hx hr).at_view p) i
  rw [view_add,add_comm (basis i)] at k
  exact k

def Gap (r : ℕ) (t : ZMod N) (x : ℤ) : Prop :=
  ∀ m : ℤ, m.natAbs ≤ r → ((x+m : ℤ) : ZMod N) ≠ t

def Safe (r : ℕ) (i : Index N) (p : L) : Prop :=
  Gap r i.1 (u₁ p) ∨ Gap r i.2 (u₂ p)

theorem gap_exists {r : ℕ} (hr : 2*r+1 < N) (s : ZMod N) : ∃ x : ℤ, Gap r s x := by
  refine ⟨s.val+(r : ℤ)+1,?_⟩
  intro m hm h
  have low : 0 < (r:ℤ)+1+m := by omega
  have high : (r:ℤ)+1+m < N := by omega
  have l : (((r:ℤ)+1+m : ℤ) : ZMod N) = 0 := by
    rw [show ((s.val:ℤ)+r+1+m) = s.val + ((r:ℤ)+1+m) by omega,Int.cast_add,
      Int.cast_natCast,ZMod.natCast_zmod_val] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have eq := ZMod.val_intCast (n := N) ((r:ℤ)+1+m)
  rw [l,ZMod.val_zero,Int.emod_eq_of_lt low.le high] at eq
  omega

theorem safe_two {r : ℕ} (hr : 2*r+1 < N) (i j : Index N) :
    ∃ p, Safe r i p ∧ Safe r j p := by
  obtain ⟨x,hx⟩ := gap_exists hr i.1
  obtain ⟨y,hy⟩ := gap_exists hr j.2
  exact ⟨point x y,.inl (by rwa [u₁_point]),.inr (by rwa [u₂_point])⟩

omit [NeZero N] in
theorem gap_add {r : ℕ} {t : ZMod N} {x : ℤ} (e : Gap r t x) (g : ℤ) :
    Gap r (t+(g:ZMod N)) (x+g) := by
  intro m hm h
  rw [add_right_comm x g,Int.cast_add] at h
  exact e m hm (add_right_cancel h)

omit [NeZero N] in
theorem Safe.shift {r : ℕ} {i : Index N} {p : L} (e : Safe r i p) (g : L) :
    Safe r (i+index N g) (p+g) := by
  unfold Safe
  rw [u₁_add,u₂_add]
  exact e.imp (fun h => gap_add h (u₁ g)) (fun h => gap_add h (u₂ g))

omit [NeZero N] in
theorem Safe.avoid {r : ℕ} {i : Index N} {p q : L} (e : Safe r i p)
    (h₁ : (u₁ q-u₁ p).natAbs ≤ r) (h₂ : (u₂ q-u₂ p).natAbs ≤ r) : index N q ≠ i := by
  rintro rfl
  rcases e with e|e
  · exact e _ h₁ (by rw [add_sub_cancel]; rfl)
  exact e _ h₂ (by rw [add_sub_cancel]; rfl)

omit [NeZero N] in
theorem remote (F : Rule 3 R) {x y : Field N} {i : Index N} {p q : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p)
    (h₁ : (u₁ q-u₁ p).natAbs ≤ 4) (h₂ : (u₂ q-u₂ p).natAbs ≤ 4) :
    paint F x q = paint F y q := by
  apply F.locality
  intro t a ha
  have z (j : Fin 3) : (a j).natAbs ≤ F.radius := by simpa using δ_le.mp ha j
  have g₀ := z 0
  have g₁ := z 1
  have g₂ := z 2
  have ne : index N (a+q) ≠ i := by
    apply s.avoid
    · rw [u₁_add]; unfold u₁ at *; omega
    rw [u₂_add]; unfold u₂ at *; omega
  simp only [view,input,e _ ne]

theorem safe_constant {K : Type} {f : L → K} {r : ℕ} {i : Index N} (hr : 2*r+1 < N)
    (diag_eq : ∀ p, f (p+diag) = f p)
    (x : ∀ p, Safe r i p → f (p+X) = f p) (y : ∀ p, Safe r i p → f (p+Y) = f p)
    {p q : L} (h : Safe r i p) (k : Safe r i q) : f p = f q := by
  obtain ⟨u,hu⟩ := gap_exists hr i.1
  obtain ⟨v,hv⟩ := gap_exists hr i.2
  have row {b : ℤ} (hb : Gap r i.2 b) (a c : ℤ) : f (point a b) = f (point c b) := by
    refine all_int (P := fun z => f (point z b) = f (point c b)) ?_ c rfl a
    intro z
    rw [point_right,x _ (.inr (by rwa [u₂_point]))]
  have col {a : ℤ} (ha : Gap r i.1 a) (b c : ℤ) : f (point a b) = f (point a c) := by
    refine all_int (P := fun z => f (point a z) = f (point a c)) ?_ c rfl b
    intro z
    rw [point_up,y _ (.inl (by rwa [u₁_point]))]
  have center (p : L) (hp : Safe r i p) : f p = f (point u v) := by
    rw [← along_diag diag_eq p]
    rcases hp with he|he
    · exact (col he _ v).trans (row hv _ u)
    exact (row he _ u).trans (col hu _ v)
  exact (center p h).trans (center q k).symm

omit [NeZero N] in
@[simp] theorem drift_u₁ (n : Fin N) : u₁ (drift n) = 0 := by simp [u₁,drift]

omit [NeZero N] in
@[simp] theorem drift_u₂ (n : Fin N) : u₂ (drift n) = 0 := by simp [u₂,drift]

theorem u₁_basis (j : Fin 3) : (u₁ (basis j)).natAbs ≤ 1 := by
  fin_cases j <;> simp [u₁,basis]
theorem u₂_basis (j : Fin 3) : (u₂ (basis j)).natAbs ≤ 1 := by
  fin_cases j <;> simp [u₂,basis]

theorem safe_state (F : Rule 3 R) (A : Routes R E D)
    {x y : Field N} {i : Index N} {p : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p) :
    state (N := N) A (paint F x) p = state A (paint F y) p := by
  apply phase_eq
  have h := phase_reads (N := N) (A.col ∘ paint F x) p 0 1
  have line (q : L) (h₁ : (u₁ q-u₁ p).natAbs ≤ 4) (h₂ : (u₂ q-u₂ p).natAbs ≤ 4)
      (l : Line (A.col ∘ paint F x) (state (N := N) A (paint F x) p) q) :
      Line (A.col ∘ paint F y) (state (N := N) A (paint F x) p) q := by
    intro n
    rw [l n]
    exact congrArg A.col (remote F e s (by simpa using h₁) (by simpa using h₂))
  exact ⟨line p (by simp) (by simp) h.first,
    line (p+X) (by simp) (by simp) h.second,line (p+X+Y) (by simp) (by simp) h.third⟩

omit [NeZero N] in
theorem safe_swap (F : Rule 3 R) (A : Routes R E D)
    {x y : Field N} {i : Index N} {p : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p) (q : L)
    (h₁ : (u₁ q-u₁ p).natAbs ≤ 2) (h₂ : (u₂ q-u₂ p).natAbs ≤ 2)
    (a b : Fin 3) :
    swap (N := N) A (paint F x) q a b = swap A (paint F y) q a b := by
  have h₃ := u₁_basis a
  have h₄ := u₁_basis b
  have h₅ := u₂_basis a
  have h₆ := u₂_basis b
  unfold swap
  congr 1
  funext n
  unfold cell
  congr 1 <;> apply remote F e s <;>
    simp only [u₁_add,u₂_add,drift_u₁,drift_u₂] <;> omega

omit [NeZero N] in
theorem safe_edges (F : Rule 3 R) (A : Routes R E D)
    {x y : Field N} {i : Index N} {p : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p) :
    east (N := N) A (paint F x) p = east A (paint F y) p ∧
    north (N := N) A (paint F x) p = north A (paint F y) p := by
  unfold east north
  rw [safe_swap F A e s (p+X+Y) (by simp) (by simp),safe_swap F A e s (p+X) (by simp) (by simp),
    safe_swap F A e s p (by simp) (by simp),safe_swap F A e s (p+X+Y) (by simp) (by simp)]
  exact ⟨rfl,rfl⟩

end

end Ribbon
end OrientedLatticeShift

/-! Changing the input by detours along safe lines. Each coordinate
change has a well-defined group label, and these labels telescope under
translation. -/

namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites Grid Coding Charts

noncomputable section

variable {N k D : ℕ} [NeZero N] {V : Type} {E : Network V} {R : Fin k → Fin k → Prop}
  {S : Label N → Prop} {x y : Field N} {i : Index N} {a b : Label N}

structure Period (F : Rule 3 R) (N : ℕ) : Prop where
  guard : 2*F.guard ≤ N
  radius : 2*(2*F.radius+4)+1 < N

namespace Period

variable {F : Rule 3 R} (P : Period F N) (A : Routes R E D)

def chart (P : Period F N) (A : Routes R E D) :
    Chart (Index N) (Label N) L (B (RingSite N) E) where
  read x := potential A (paint F x)
  safe := Safe (2*F.radius+4)
  common := safe_two P.radius

theorem flat : Compatible (mix N) (P.chart A) := by
  intro S h x y i hx hy l p hp
  have sx := paint_legal F h hx P.guard
  have sy := paint_legal F h hy P.guard
  let f := (P.chart A).read
  apply safe_constant (f := fun t => f x t * (f y t)⁻¹) P.radius _ _ _
    ((P.chart A).common i i).choose_spec.1 hp
  · intro t
    dsimp only [f,chart]
    rw [pot_diag,pot_diag]
  · intro t ht
    dsimp only [f,chart]
    rw [pot_east sx (paint_cycle _ _),pot_east sy (paint_cycle _ _),
      (safe_edges F A l ht).1,mul_inv_rev]
    simp [mul_assoc]
  intro t ht
  dsimp only [f,chart]
  rw [pot_north (paint_cycle _ _),pot_north (paint_cycle F y),
    (safe_edges F A l ht).2,mul_inv_rev]
  simp [mul_assoc]

theorem edge_legal (hs : (mix N).clique S) (hx : Charts.In S x) (hy : Charts.In S y)
    (h : Apart i x y) :
    Legal (motion _ E) ((P.chart A).step i x y)
      (state A (paint F x) 0) (state A (paint F y) 0) := by
  let p := ((P.chart A).common i i).choose
  have hp : Safe (2*F.radius+4) i p := ((P.chart A).common i i).choose_spec.1
  have l := pot_legal (paint_legal F hs hx P.guard) (paint_cycle _ _) A p
  have r := pot_legal (paint_legal F hs hy P.guard) (paint_cycle _ _) A p
  rw [safe_state F A h hp] at l
  exact l.mul r.inv

theorem path_legal {g : B (RingSite N) E} (hs : (mix N).clique S)
    (h : Charts.Path (P.chart A) S x y g) :
    Legal (motion _ E) g (state A (paint F x) 0) (state A (paint F y) 0) := by
  induction h with
  | nil => simp
  | cons i e l p ih => exact (P.edge_legal A hs e p.start l).mul ih

theorem direct_legal (h : (mix N).pair a b) :
    Legal (motion _ E) (direct (P.chart A) a b)
      (state A (paint F (Charts.const _ a)) 0) (state A (paint F (Charts.const _ b)) 0) :=
  P.path_legal A (pair_ok h) (direct_path _ (.inl rfl) (.inr rfl))

theorem bridge_legal (a b : Label N) :
    Legal (motion _ E) (bridge (mix N) (P.chart A) a b)
      (state A (paint F (Charts.const _ a)) 0) (state A (paint F (Charts.const _ b)) 0) := by
  obtain ⟨t,at',bt,_,_⟩ := (mix N).hub a b a b
  rw [(P.flat A).bridge_eq at' bt]
  exact (P.direct_legal A at').mul (P.direct_legal A ((mix N).symm bt))

def moved (g : L) (S : Label N → Prop) (b : Label N) := ∃ a, S a ∧ translateLabel g a = b

omit [NeZero N] in
theorem moved_clique (g : L) (h : (mix N).clique S) : (mix N).clique (moved g S) := by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact translate_pair g (h a b ha hb)

omit [NeZero N] in
theorem moved_in (g : L) (h : Charts.In S x) : Charts.In (moved g S) (moveField g x) :=
  fun _ => ⟨_,h _,rfl⟩

omit [NeZero N] in
theorem moved_apart (g : L) (e : Apart i x y) :
    Apart (i+index N g) (moveField g x) (moveField g y) := by
  intro j hj
  unfold moveField
  rw [e _ (fun h => hj (sub_eq_iff_eq_add.mp h))]

def prefixMotion (A : Routes R E D) (F : Rule 3 R) (x : Field N) (g : L) : B (RingSite N) E :=
  potential A (paint F (moveField g x)) g

theorem edge_translate (hs : (mix N).clique S) (hx : Charts.In S x) (hy : Charts.In S y)
    (h : Apart i x y) (g : L) :
    (P.chart A).step (i+index N g) (moveField g x) (moveField g y) =
      prefixMotion A F x g * spin (height N g) ((P.chart A).step i x y) *
        (prefixMotion A F y g)⁻¹ := by
  obtain ⟨p,hp,_⟩ := safe_two P.radius i i
  rw [P.flat A _ hs hx hy h p hp,P.flat A _ (moved_clique g hs) (moved_in g hx)
    (moved_in g hy) (moved_apart _ h) (p+g) (hp.shift _)]
  simp only [Chart.gap,chart,prefixMotion]
  rw [pot_translate (paint_legal F hs hx P.guard) (paint_cycle _ _) A g (paint_shift F x g),
    pot_translate (paint_legal F hs hy P.guard) (paint_cycle _ _) A g (paint_shift F y g)]
  simp [map_mul,map_inv,mul_inv_rev,mul_assoc]

theorem path_translate {v : B (RingSite N) E} (hs : (mix N).clique S)
    (h : Charts.Path (P.chart A) S x y v) (g : L) :
    Charts.Path (P.chart A) (moved g S) (moveField g x) (moveField g y)
      (prefixMotion A F x g * spin (height N g) v * (prefixMotion A F y g)⁻¹) := by
  induction h with
  | nil e =>
    rw [map_one,mul_one,mul_inv_cancel]
    exact .nil (moved_in _ e)
  | cons i e l p ih =>
    have q := Charts.Path.cons _ (moved_in _ e) (moved_apart _ l) ih
    rw [P.edge_translate A hs e p.start l g] at q
    simpa only [map_mul,mul_assoc,inv_mul_cancel_left] using q

def base (F : Rule 3 R) (a : Label N) := paint F (Charts.const (Index N) a)

omit [NeZero N] in
theorem base_legal (P : Period F N) (a : Label N) : LegalColor R (base F a) :=
  paint_legal F (pair_ok ((mix N).refl a)) (fun _ => .inl rfl) P.guard

theorem base_cycle (F : Rule 3 R) (a : Label N) : Cycle N (base F a) := paint_cycle _ _

theorem base_move (F : Rule 3 R) (a : Label N) (g p : L) :
    base F (translateLabel g a) (p+g) = base F a p := paint_shift F (Charts.const _ a) g p

def routeTo (A : Routes R E D) (F : Rule 3 R) (a : Label N) (g : L) : B (RingSite N) E :=
  potential A (base F (translateLabel g a)) g

theorem direct_translate (h : (mix N).pair a b) (g : L) :
    direct (P.chart A) (translateLabel g a) (translateLabel g b) =
      routeTo A F a g * spin (height N g) (direct (P.chart A) a b) * (routeTo A F b g)⁻¹ := by
  have hc := pair_ok h
  have p := P.path_translate A hc (direct_path _ (.inl rfl) (.inr rfl)) g
  have q := direct_path (P.chart A) (S := moved g (Pair a b)) (a := translateLabel g a)
    (b := translateLabel g b) ⟨a,.inl rfl,rfl⟩ ⟨b,.inr rfl,rfl⟩
  exact q.unique p (P.flat A _ (moved_clique g hc))

theorem bridge_translate (a b : Label N) (g : L) :
    bridge (mix N) (P.chart A) (translateLabel g a) (translateLabel g b) =
      routeTo A F a g * spin (height N g) (bridge (mix N) (P.chart A) a b) *
        (routeTo A F b g)⁻¹ := by
  obtain ⟨t,a₀,b₀,_,_⟩ := (mix N).hub a b a b
  rw [(P.flat A).bridge_eq (translate_pair g a₀) (translate_pair g b₀),
    P.direct_translate A a₀,P.direct_translate A ((mix N).symm b₀),(P.flat A).bridge_eq a₀ b₀]
  simp [mul_assoc]

theorem route_add (P : Period F N) (a : Label N) (g h : L) :
    routeTo A F a (g+h) = routeTo A F (translateLabel h a) g *
      spin (height N g) (routeTo A F a h) := by
  unfold routeTo
  rw [← translate_plus,add_comm g h]
  exact pot_translate (P.base_legal _) (base_cycle _ _) A g (base_move F _ _) h

/-- Move the input first, then the path. -/
def coc (P : Period F N) (A : Routes R E D) (a : Label N) (g : L) : B (RingSite N) E :=
  bridge (mix N) (P.chart A) a (translateLabel g a) * routeTo A F a g

theorem system (a : Label N) :
    Transport (height N) (state A (base F a) 0) (P.coc A a) where
  valid := valid_state (P.base_legal _) (base_cycle _ _) _ _
  legal g := by
    have h := P.bridge_legal A a (translateLabel g a)
    have e := pot_legal (P.base_legal (translateLabel g a)) (base_cycle _ _) A g
    have eq := state_translate (N := N) A g (base_move F a g) 0
    rw [zero_add] at eq
    rw [← eq]
    exact h.mul e
  cocycle g h := by
    unfold coc
    rw [P.route_add A,← translate_plus,
      ← (P.flat A).join a (translateLabel g a) (translateLabel g (translateLabel h a)),
      P.bridge_translate A]
    simp only [map_mul,mul_assoc,inv_mul_cancel_left]

theorem period_eq (a : Label N) (p : L) :
    P.coc A a (N • p) = potential A (base F a) (N • p) := by
  rw [coc,routeTo,translate_period,(P.flat A).one,one_mul]

theorem extract (A : Routes R E D) (P : Period F N) : Short E D := by
  let a : Label N := (0,0)
  have per : P.coc A a (N • diag) = 1 := by
    rw [period_eq]
    suffices ∀ m : ℕ, potential (N := N) A (base F a) (m • diag) = 1 from this N
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,pot_diag,ih]
  have h (i : Fin 3) : len (P.coc A a (N • basis i)) ≤ N * (2*N*D) := by
    rw [period_eq]
    exact pot_bound (P.base_legal _) (base_cycle _ _) _ _ _
  exact (P.system A a).short (height_step N 0) (height_step N 1) (height_step N 2)
    per (h 0) (h 1) (h 2)

end Period

/-- The motion obstruction. This is the only interface to the
higher-dimensional lower bound needed by the finite certificates. -/
theorem short_motion (A : Routes R E D) (h : ContinuousTo 3 R) : Short E D := by
  obtain ⟨F⟩ := transfer (by decide : 0 < 3) h
  let n := 2*F.guard + 2*(2*F.radius+4) + 2
  have : NeZero n := ⟨by unfold n; omega⟩
  have p : Period F n := ⟨by unfold n; omega,by unfold n; omega⟩
  exact Period.extract A p

end

end Ribbon
end OrientedLatticeShift

/-! A small set of relations is enough to verify the cube condition.
A chord splits a hexagon into two squares together with triangle moves
at a fixed site. No distinctness assumption on colors is needed. -/

namespace OrientedLatticeShift
namespace Faces

open Trace Sites Tokens
noncomputable section

section Identities

variable {H : Type} [Group H]

theorem swap_triangle {x y z : H} (h : x*y = z) : z*y⁻¹ = x := by
  rw [← h,mul_inv_cancel_right]

theorem swap_triangle' {x y z : H} (h : x*y = z) : x⁻¹*z = y := by
  rw [← h,inv_mul_cancel_left]

theorem swap_square {x y z t : H} (h : x*y = z*t) : x⁻¹*z = y*t⁻¹ := by
  have e := congrArg (fun p => x⁻¹*p*t⁻¹) h
  simpa [mul_assoc] using e.symm

theorem swap_square' {x y z t : H} (h : x*y = z*t) : t*y⁻¹ = z⁻¹*x := by
  exact (swap_square h.symm).symm

def Hex (x y z r s t : H) := x*y*z*r*s*t = 1

theorem Hex.shift {x y z r s t : H} (h : Hex z r s t x y) : Hex x y z r s t := by
  unfold Hex at *
  rw [mul_assoc _ x y] at h
  simpa only [mul_assoc] using mul_eq_one_comm.mp h

theorem Hex.chord {x y z r s t u v w m : H}
    (a : x*y = u*v) (b : v*z = w) (c : w*r = m*s⁻¹)
    (d : u*m = t⁻¹) : Hex x y z r s t := by
  unfold Hex
  rw [a,mul_assoc u v,b,mul_assoc u w,c,← mul_assoc u m,d]
  simp [mul_assoc]

end Identities

variable {C V : Type} {E : Network V} {R : C → C → Prop}

abbrev Paths (C : Type) {V : Type} (E : Network V) := C → C → C → C → List (Edge E)

def Line3 (R : C → C → Prop) (a b c d t : C) :=
  R a b ∧ R a c ∧ R a d ∧ R b t ∧ R c t ∧ R d t

def Rect (R : C → C → Prop) (a b c e f h : C) :=
  R a b ∧ R a c ∧ R b e ∧ R c e ∧ R b f ∧ R c f ∧ R e h ∧ R f h

def Sq (P : Paths C E) (a b c e f h : C) : Prop :=
  spell (0:J) (P a b c e) * spell 1 (P c e f h) =
    spell 1 (P b e f h) * spell 0 (P a b c f)

def Cell (P : Paths C E) (a b c d e f g h : C) :=
  Cube (P a b c e) (P c e g h) (P a c d g) (P d g f h) (P a d b f) (P b f e h)

structure Laws (R : C → C → Prop) (P : Paths C E) : Prop where
  rev : ∀ {a b c d}, Diamond R a b c d → P a c b d = back (P a b c d)
  tri : ∀ {a b c d t}, Line3 R a b c d t → ∀ s : J,
    spell s (P a b c t) * spell s (P a c d t) = spell s (P a b d t)
  square : ∀ {a b c e f h}, Rect R a b c e f h → Sq P a b c e f h
  hollow : ∀ {a b c d e f g h}, Box R a b c d e f g h → ¬R b g → ¬R c f → ¬R d e →
    Cell P a b c d e f g h

variable {P : Paths C E} {a b c d e f g h : C}

theorem Laws.with_chord (l : Laws R P) (w : Box R a b c d e f g h) (ch : R b g) :
    Cell P a b c d e f g h := by
  obtain ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ := w
  have s₁ := l.square (a := a) (b := b) (c := c) (e := e) (f := g) (h := h)
    ⟨ab,ac,be,ce,ch,cg,eh,gh⟩
  have s₂ := l.square (a := a) (b := b) (c := d) (e := g) (f := f) (h := h)
    ⟨ab,ad,ch,dg,bf,df,gh,fh⟩
  have t₁ := l.tri (a := a) (b := b) (c := c) (d := d) (t := g) ⟨ab,ac,ad,ch,cg,dg⟩ 0
  have t₂ := l.tri (a := b) (b := e) (c := g) (d := f) (t := h) ⟨be,ch,bf,eh,gh,fh⟩ 1
  have r₁ : P a b d f = back (P a d b f) := l.rev ⟨ad,df,ab,bf⟩
  have r₂ : P b e f h = back (P b f e h) := l.rev ⟨bf,fh,be,eh⟩
  unfold Sq at s₁ s₂
  rw [r₁,spell_back] at s₂
  rw [r₂,spell_back] at t₂
  exact Hex.chord s₁ t₁ s₂ t₂

theorem Laws.all (l : Laws R P) (w : Box R a b c d e f g h) :
    Cell P a b c d e f g h := by
  by_cases a₁ : R b g
  · exact l.with_chord w a₁
  obtain ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ := w
  by_cases a₂ : R c f
  · have u : Box R a c d b g e f h := ⟨ac,ad,ab,cg,dg,ce,be,df,bf,gh,eh,fh⟩
    exact Hex.shift (l.with_chord u a₂)
  by_cases a₃ : R d e
  · have u : Box R a d b c f g e h := ⟨ad,ab,ac,df,bf,dg,cg,be,ce,fh,gh,eh⟩
    exact Hex.shift (Hex.shift (l.with_chord u a₃))
  exact l.hollow ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ a₁ a₂ a₃

def Tri (P : Paths C E) (a b c d t : C) := ∀ s : J,
  spell s (P a b c t) * spell s (P a c d t) = spell s (P a b d t)

structure Ordered {k : ℕ} (R : Fin k → Fin k → Prop) (P : Paths (Fin k) E) : Prop where
  refl : ∀ a b t, P a b b t = []
  rev : ∀ a b c t, P a c b t = back (P a b c t)
  tri : ∀ {a b c d t}, Line3 R a b c d t → b < c → c < d → Tri P a b c d t
  square : ∀ {a b c e f h}, Rect R a b c e f h → b < c → e < f → Sq P a b c e f h
  hollow : ∀ {a b c d e f g h}, Box R a b c d e f g h → ¬R b g → ¬R c f → ¬R d e →
    Cell P a b c d e f g h

namespace Ordered
variable {k : ℕ} {R : Fin k → Fin k → Prop} {P : Paths (Fin k) E}
  {a b c d e f g h t : Fin k} (o : Ordered R P)

include o

theorem inv (a b c t : Fin k) (s : J) :
    spell s (P a c b t) = (spell s (P a b c t))⁻¹ := by rw [o.rev a b c,spell_back]

theorem first (l : Tri P a b c d t) : Tri P a c b d t := by
  intro s
  rw [o.inv a b c t]
  exact swap_triangle' (l s)

theorem last (l : Tri P a b c d t) : Tri P a b d c t := by
  intro s
  rw [o.inv a c d t]
  exact swap_triangle (l s)

theorem close_tri (h : Line3 R a b c d t) : Tri P a b c d t := by
  obtain ⟨ab,ac,ad,bt,ct,dt⟩ := h
  rcases lt_trichotomy b c with bc|rfl|cb
  · rcases lt_trichotomy c d with cd|rfl|dc
    · exact o.tri ⟨ab,ac,ad,bt,ct,dt⟩ bc cd
    · intro s; rw [o.refl,spell_nil,mul_one]
    rcases lt_trichotomy b d with bd|rfl|db
    · exact o.last (o.tri ⟨ab,ad,ac,bt,dt,ct⟩ bd dc)
    · intro s; rw [o.inv a b c,o.refl,spell_nil,mul_inv_cancel]
    exact o.last (o.first (o.tri ⟨ad,ab,ac,dt,bt,ct⟩ db bc))
  · intro s; rw [o.refl,spell_nil,one_mul]
  apply o.first
  rcases lt_trichotomy b d with bd|rfl|db
  · exact o.tri ⟨ac,ab,ad,ct,bt,dt⟩ cb bd
  · intro s; rw [o.refl,spell_nil,mul_one]
  rcases lt_trichotomy c d with cd|rfl|dc
  · exact o.last (o.tri ⟨ac,ad,ab,ct,dt,bt⟩ cd db)
  · intro s; rw [o.inv a c b,o.refl,spell_nil,mul_inv_cancel]
  exact o.last (o.first (o.tri ⟨ad,ac,ab,dt,ct,bt⟩ dc cb))

theorem flip_first (l : Sq P a b c e f h) : Sq P a c b e f h := by
  unfold Sq at *
  rw [o.inv a b c e,o.inv a b c f]
  exact swap_square l

theorem flip_last (l : Sq P a b c e f h) : Sq P a b c f e h := by
  unfold Sq at *
  rw [o.inv b e f h,o.inv c e f h]
  exact swap_square' l

theorem close_sq (l : Rect R a b c e f h) : Sq P a b c e f h := by
  obtain ⟨ab,ac,be,ce,bf,cf,eh,fh⟩ := l
  rcases lt_trichotomy b c with bc|rfl|cb
  · rcases lt_trichotomy e f with ef|rfl|fe
    · exact o.square ⟨ab,ac,be,ce,bf,cf,eh,fh⟩ bc ef
    · simp [Sq,o.refl]
    exact o.flip_last (o.square ⟨ab,ac,bf,cf,be,ce,fh,eh⟩ bc fe)
  · simp [Sq,o.refl]
  apply o.flip_first
  rcases lt_trichotomy e f with ef|rfl|fe
  · exact o.square ⟨ac,ab,ce,be,cf,bf,eh,fh⟩ cb ef
  · simp [Sq,o.refl]
  exact o.flip_last (o.square ⟨ac,ab,cf,bf,ce,be,fh,eh⟩ cb fe)

theorem laws : Laws R P where
  rev _ := o.rev _ _ _ _
  tri h := o.close_tri h
  square h := o.close_sq h
  hollow := o.hollow

end Ordered

end

end Faces
end OrientedLatticeShift

/-! A kernel-checkable elimination procedure for a finite list of two-site
moves. It only commutes moves on disjoint edges in different slots. -/

namespace OrientedLatticeShift
namespace Certificate
open Trace Tokens Sites Faces

abbrev Hop := ℕ × ℕ
abbrev Route := List Hop
abbrev Mark := Bool × Hop

def reverse (u : Route) := u.reverse.map Prod.swap

@[simp] theorem reverse_nil : reverse [] = [] := rfl
@[simp] theorem reverse_cons (a : Hop) (u : Route) :
    reverse (a::u) = reverse u ++ [a.swap] := by simp [reverse]

@[simp] theorem reverse_reverse (u : Route) : reverse (reverse u) = u := by
  simp [reverse,Function.comp_def]

def opposite (a b : Mark) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.2 && a.2.2 == b.2.1

def commute (a b : Mark) : Bool :=
  a.1 != b.1 && a.2.1 != b.2.1 && a.2.1 != b.2.2 && a.2.2 != b.2.1 && a.2.2 != b.2.2

def reduceHead (a : Mark) : List Mark → List Mark
  | [] => [a]
  | b::l => if opposite a b then l else
      if commute a b then b::reduceHead a l else a::b::l

def reduceMarks : List Mark → List Mark
  | [] => []
  | a::l => reduceHead a (reduceMarks l)

def mark (t : Bool) (u : Route) := u.map (Prod.mk t)

def triangleTest (u v w : Route) : Bool :=
  (reduceMarks (mark false u ++ mark false v ++ mark false (reverse w))).isEmpty

def squareTest (u v w z : Route) : Bool :=
  (reduceMarks (mark false u ++ mark true v ++ mark false (reverse z) ++
    mark true (reverse w))).isEmpty

def hexTest (u v w x y z : Route) : Bool :=
  (reduceMarks (mark false u ++ mark true v ++ mark false w ++
    mark true x ++ mark false y ++ mark true z)).isEmpty

noncomputable section

variable {E : Network ℕ} {u v w x y z : Route}

open Classical in
def single (E : Network ℕ) (a : Hop) : List (Edge E) :=
  if h : E.adj a.1 a.2 then [⟨a.1,a.2,h⟩] else []

def liftPath (E : Network ℕ) (u : Route) : List (Edge E) := u.flatMap (single E)

theorem single_rev (a : Hop) : single E a.swap = back (single E a) := by
  by_cases e : E.adj a.1 a.2
  · have f : E.adj a.swap.1 a.swap.2 := E.rev e
    rw [single,dif_pos f,single,dif_pos e]; rfl
  have f : ¬E.adj a.swap.1 a.swap.2 := fun k => e (E.rev k)
  rw [single,dif_neg f,single,dif_neg e]; rfl

@[simp] theorem lift_nil : liftPath E [] = [] := rfl

theorem lift_cons (a : Hop) (u : Route) :
    liftPath E (a::u) = single E a ++ liftPath E u := rfl

theorem lift_rev (u : Route) : liftPath E (reverse u) = back (liftPath E u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [reverse_cons,lift_cons,back_append,← ih,← single_rev]
    simp [liftPath]

theorem single_mem {e : Edge E} {a : Hop} (h : e ∈ single E a) :
    e.src = a.1 ∧ e.dst = a.2 := by
  unfold single at h
  split at h
  · rw [List.mem_singleton.mp h]; exact ⟨rfl,rfl⟩
  contradiction

def side (i j : J) (t : Bool) := if t then j else i
def letter (E : Network ℕ) (i j : J) (a : Mark) : B J E :=
  spell (side i j a.1) (single E a.2)

theorem letter_inv (E : Network ℕ) (i j : J) {a b : Mark} (h : opposite a b) :
    letter E i j b = (letter E i j a)⁻¹ := by
  have e : b = (a.1,a.2.swap) := by
    simp only [opposite,Bool.and_eq_true,beq_iff_eq] at h
    exact Prod.ext h.1.1.symm (Prod.ext h.2.symm h.1.2.symm)
  rw [e]
  simp only [letter,single_rev,spell_back]

theorem letter_comm (E : Network ℕ) {i j : J} (e : i ≠ j) {a b : Mark} (h : commute a b) :
    Commute (letter E i j a) (letter E i j b) := by
  simp only [commute,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨t,n₁⟩,n₂⟩,n₃⟩,n₄⟩ := h
  apply commute_spell
  · revert t
    cases a.1 <;> cases b.1 <;> simp [side,e,Ne.symm e]
  intro _ p hp q hq
  obtain ⟨ps,pd⟩ := single_mem hp
  obtain ⟨qs,qd⟩ := single_mem hq
  change ∀ s, p.has s → ¬q.has s
  simp only [Edge.has,ps,pd,qs,qd]
  rintro _ (rfl|rfl) (k|k) <;> contradiction

def evaluate (E : Network ℕ) (i j : J) := Trace.value (letter E i j)

theorem head_ok (E : Network ℕ) {i j : J} (e : i ≠ j) (a : Mark) (l : List Mark) :
    evaluate E i j (reduceHead a l) = letter E i j a * evaluate E i j l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold evaluate at *
    rw [reduceHead,value]
    split
    · rename_i h; rw [letter_inv E _ _ h,mul_inv_cancel_left]
    split
    · rename_i h
      rw [value,ih,← mul_assoc,← (letter_comm E e h).eq,mul_assoc]
    rfl

theorem marks_ok (E : Network ℕ) {i j : J} (e : i ≠ j) (l : List Mark)
    (h : (reduceMarks l).isEmpty) : evaluate E i j l = 1 := by
  have k (w : List Mark) : evaluate E i j (reduceMarks w) = evaluate E i j w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [reduceMarks,head_ok _ e,ih]; rfl
  rw [← k,List.isEmpty_iff.mp h]; rfl

theorem eval_append (i j : J) (l m : List Mark) :
    evaluate E i j (l++m) = evaluate E i j l * evaluate E i j m := value_append _ _ _

theorem eval_mark (i j : J) (t : Bool) (u : Route) :
    evaluate E i j (mark t u) = spell (side i j t) (liftPath E u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change letter _ _ _ (t,a) * evaluate _ _ _ (mark t u) = _
    rw [ih,lift_cons,spell_append]
    rfl

theorem triangle_ok (E : Network ℕ) (h : triangleTest u v w) (s : J) :
    spell s (liftPath E u) * spell s (liftPath E v) = spell s (liftPath E w) := by
  unfold triangleTest at h
  have l := marks_ok E (show s ≠ s+1 by simp) _ h
  simp only [eval_append,eval_mark,side,Bool.false_eq_true,if_false,lift_rev,spell_back] at l
  exact mul_inv_eq_one.mp l

theorem square_ok (E : Network ℕ) (h : squareTest u v w z) :
    spell (0 : J) (liftPath E u) * spell 1 (liftPath E v) =
      spell 1 (liftPath E w) * spell 0 (liftPath E z) := by
  unfold squareTest at h
  have l := marks_ok E (show (0 : J) ≠ 1 by decide) _ h
  simp only [eval_append,eval_mark,side,Bool.false_eq_true,if_false,if_true,lift_rev,spell_back] at l
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev,← mul_assoc]
  exact l

theorem hex_ok (E : Network ℕ) (h : hexTest u v w x y z) :
    Cube (liftPath E u) (liftPath E v) (liftPath E w) (liftPath E x)
      (liftPath E y) (liftPath E z) := by
  unfold hexTest at h
  have l := marks_ok E (show (0 : J) ≠ 1 by decide) _ h
  simpa only [Cube,eval_append,eval_mark,side,Bool.false_eq_true,if_false,if_true] using l

end

end Certificate
end OrientedLatticeShift

/-! Decoding small finite witnesses. The table hash is only an index.
Every required route is checked against its actual endpoints. -/

namespace OrientedLatticeShift
namespace Certificate
open Trace Tokens Sites Faces

def arcBit (k M x y : ℕ) := Check.bit M (k*x+y) == 1

def edgeBit (n M x y : ℕ) : Bool :=
  x != y && (n == 0 || (x < n && y < n && arcBit n M x y && arcBit n M y x))

def graph (n M : ℕ) : Network ℕ where
  adj x y := edgeBit n M x y
  rev := by
    intro x y h
    simp only [edgeBit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at *
    exact ⟨h.1.symm,h.2.imp_right (fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨⟨b,a⟩,d⟩,c⟩)⟩
  ne := by
    intro x y h; simp only [edgeBit,Bool.and_eq_true,bne_iff_ne] at h; exact h.1

def chain (c : ℕ) : ℕ → List ℕ → Route
  | b, [] => [(b,c)]
  | b, i::l => (b,i)::chain c i l

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else ((n &&& 63)-1) :: unpack k (n >>> 6)

def key (a b c d : ℕ) := ((a*7+b)*7+c)*7+d

def fetch (W m s T a b c d : ℕ) :=
  let r := (key a b c d * s % 2411) % m
  let v := (T >>> (r*W)) &&& ((1 <<< W)-1)
  chain c b (unpack 6 v)

def route (W m s T a b c d : ℕ) : Route :=
  if b < c then fetch W m s T a b c d
  else if c < b then reverse (fetch W m s T a c b d) else []

def pathOK (n M a d c : ℕ) : ℕ → Route → Bool
  | b, [] => b == c
  | b, (x,y)::u => b == x && edgeBit n M x y && x != a && y != a && x != d && y != d &&
    pathOK n M a d c y u

def routeOK (n M D a b c d : ℕ) (u : Route) : Bool :=
  u.length ≤ D && pathOK n M a d c b u

def each (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => below f n && f n

theorem each_ok {f : ℕ → Bool} (h : each f) (i : Fin 7) : f i := by
  simp only [each,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  exact h₆

theorem below_ok {f : ℕ → Bool} {n : ℕ} (h : below f n) {i : ℕ} (e : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with l|rfl
    · exact ih h.1 l
    exact h.2

noncomputable section
variable {n M D W m s T a b c d : ℕ} {u : Route} {E : Network ℕ}

theorem route_rev (W m s T a b c d : ℕ) :
    route W m s T a c b d = reverse (route W m s T a b c d) := by
  unfold route
  split_ifs <;> first | omega | rfl | simp

def SafePath (E : Network ℕ) (D a b c d : ℕ) (u : List (Edge E)) : Prop :=
  Walk u b c ∧ (∀ e ∈ u, ¬e.has a ∧ ¬e.has d) ∧ u.length ≤ D

theorem walk_rev {w : List (Edge E)} (h : Walk w b c) : Walk (back w) c b := by
  induction w generalizing b with
  | nil => exact (walk_nil.mp h).symm
  | cons x w ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    rw [back_cons]
    exact (ih l).append (walk_cons.mpr ⟨rfl,e.symm⟩)

theorem SafePath.rev {w : List (Edge E)} (h : SafePath E D a b c d w) :
    SafePath E D a c b d (back w) := by
  refine ⟨walk_rev h.1,?_,by rw [length_back]; exact h.2.2⟩
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  simpa only [bar_has] using h.2.1 q (List.mem_reverse.mp hq)

theorem check_path (h : pathOK n M a d c b u) :
    Walk (liftPath (graph n M) u) b c ∧
    (∀ e ∈ liftPath (graph n M) u, ¬e.has a ∧ ¬e.has d) ∧
    (liftPath (graph n M) u).length = u.length := by
  induction u generalizing b with
  | nil => simp [pathOK] at h; simp [h]
  | cons t u ih =>
    obtain ⟨i,j⟩ := t
    simp only [pathOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl,edge⟩,i₁⟩,j₁⟩,i₂⟩,j₂⟩,ok⟩ := h
    obtain ⟨w,p,l⟩ := ih ok
    rw [lift_cons,single,dif_pos (show (graph n M).adj _ _ from edge),List.singleton_append]
    refine ⟨walk_cons.mpr ⟨rfl,w⟩,?_,by simp [l]⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|k
    · exact ⟨fun z => z.elim i₁.symm j₁.symm,fun z => z.elim i₂.symm j₂.symm⟩
    exact p e k

theorem check_route (h : routeOK n M D a b c d u) :
    SafePath (graph n M) D a b c d (liftPath (graph n M) u) := by
  simp only [routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨w,e,l⟩ := check_path h.2
  exact ⟨w,e,l ▸ h.1⟩

def plan (n M W m s T : ℕ) : Paths (Fin 7) (graph n M) :=
  fun a b c d => liftPath (graph n M) (route W m s T a b c d)

end

end Certificate
end OrientedLatticeShift

/-! The checks quantify over all possible endpoints. The order on the
seven colors only removes repetitions justified in Faces. -/

namespace OrientedLatticeShift
namespace Certificate
open Trace Tokens Sites Faces

def guard (p v : Bool) := if p then v else true

def testSmall (A n M D W m s T : ℕ) : Bool :=
  let r := arcBit 7 A
  let p := route W m s T
  each fun a => !(r a a) &&
    each fun b => guard (r a b) <|
    each fun c => guard (b < c && r a c) <|
    each fun e => guard (r b e && r c e) <|
      routeOK n M D a b c e (p a b c e) &&
      (each fun d => guard (c < d && r a d && r d e) <|
        triangleTest (p a b c e) (p a c d e) (p a b d e)) &&
      (each fun f => guard (e < f && r b f && r c f) <|
        each fun h => guard (r e h && r f h) <|
          squareTest (p a b c e) (p c e f h) (p b e f h) (p a b c f))

def testHex (A W m s T : ℕ) : Bool :=
  let r := arcBit 7 A
  let p := route W m s T
  each fun a => each fun b => guard (r a b) <|
    each fun c => guard (b != c && r a c) <|
    each fun e => guard (r b e && r c e) <|
    each fun d => guard (r a d && !(r d e)) <|
    each fun f => guard (r b f && r d f && !(r c f)) <|
    each fun g => guard (r c g && r d g && !(r b g)) <|
    each fun h => guard (r e h && r f h && r g h) <|
      hexTest (p a b c e) (p c e g h) (p a c d g)
        (p d g f h) (p a d b f) (p b f e h)

theorem guarded {p v : Bool} (h : guard p v) (e : p) : v := by simpa [guard,e] using h

theorem both {p v : Bool} (e : p) (f : v) : (p && v) = true := by simp [e,f]

theorem split_ok {p v : Bool} (h : p && v) : p = true ∧ v = true := by simpa using h

theorem negated {p : Bool} (h : ¬p = true) : (!p) = true := by cases p <;> simp_all

theorem decide_lt {i j : Fin 7} (h : i < j) : decide (i.val < j.val) = true :=
  decide_eq_true (show i.val < j.val from h)

variable {A n M D W m s T : ℕ} {a b c d e f g h : Fin 7}

theorem yes (a b : Fin 7) (e : Check.arc 7 A a b) : arcBit 7 A a b :=
  beq_iff_eq.mpr e

theorem no (a b : Fin 7) (e : ¬ Check.arc 7 A a b) : (!(arcBit 7 A a b)) = true :=
  negated (fun h => e (beq_iff_eq.mp h))

def data (n M D W m s T : ℕ) (a b c e : Fin 7) : Bool :=
  let p := route W m s T
  routeOK n M D a b c e (p a b c e)

theorem nodiag (test : testSmall A n M D W m s T) : ∀ a : Fin 7, ¬Check.arc 7 A a a := by
  intro a h
  dsimp only [testSmall] at test
  have t := (split_ok (each_ok test a)).1
  simp [yes _ _ h] at t

theorem ordered_data (test : testSmall A n M D W m s T)
    (r : Diamond (Check.arc 7 A) a b c e) (l : b < c) :
    data n M D W m s T a b c e := by
  obtain ⟨ab,be,ac,ce⟩ := r
  dsimp only [testSmall] at test
  have t := (split_ok (each_ok test a)).2
  have t := guarded (each_ok t b) (yes _ _ ab)
  have t := guarded (each_ok t c) (both (decide_lt l) (yes _ _ ac))
  have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
  exact (split_ok (split_ok t).1).1

theorem all_data (test : testSmall A n M D W m s T)
    (r : Diamond (Check.arc 7 A) a b c e) :
    SafePath (graph n M) D a b c e (plan n M W m s T a b c e) := by
  rcases lt_trichotomy b c with l|rfl|l
  · have h := ordered_data test r l
    unfold data at h
    exact check_route h
  · simp [SafePath,plan,route]
  have rr : Diamond (Check.arc 7 A) a c b e := ⟨r.2.2.1,r.2.2.2,r.1,r.2.1⟩
  have h := ordered_data test rr l
  unfold data at h
  have q := (check_route h).rev
  unfold plan
  rw [route_rev W m s T a c b,lift_rev]
  exact q

theorem check_faces (test : testSmall A n M D W m s T) (hex : testHex A W m s T) :
    Ordered (Check.arc 7 A) (plan n M W m s T) where
  refl := by intro a b c; simp [plan,route]
  rev := by intro a b c d; unfold plan; rw [route_rev W m s T a b c,lift_rev]
  tri := by
    intro a b c d e h l k
    obtain ⟨ab,ac,ad,be,ce,de⟩ := h
    dsimp only [testSmall] at test
    have t := (split_ok (each_ok test a)).2
    have t := guarded (each_ok t b) (yes _ _ ab)
    have t := guarded (each_ok t c) (both (decide_lt l) (yes _ _ ac))
    have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
    have t := (split_ok (split_ok t).1).2
    have t := guarded (each_ok t d) (both (both (decide_lt k) (yes _ _ ad)) (yes _ _ de))
    exact triangle_ok _ t
  square := by
    intro a b c e f h r l k
    obtain ⟨ab,ac,be,ce,bf,cf,eh,fh⟩ := r
    dsimp only [testSmall] at test
    have t := (split_ok (each_ok test a)).2
    have t := guarded (each_ok t b) (yes _ _ ab)
    have t := guarded (each_ok t c) (both (decide_lt l) (yes _ _ ac))
    have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
    have t := (split_ok t).2
    have t := guarded (each_ok t f) (both (both (decide_lt k) (yes _ _ bf)) (yes _ _ cf))
    have t := guarded (each_ok t h) (both (yes _ _ eh) (yes _ _ fh))
    exact square_ok _ t
  hollow := by
    intro a b c d e f g h r bg cf de
    obtain ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ := r
    have bc : (b.val != c.val) = true :=
      bne_iff_ne.mpr (fun eq => bg ((Fin.ext eq : b = c).symm ▸ cg))
    dsimp only [testHex] at hex
    have t := guarded (each_ok (each_ok hex a) b) (yes _ _ ab)
    have t := guarded (each_ok t c) (both bc (yes _ _ ac))
    have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
    have t := guarded (each_ok t d) (both (yes _ _ ad) (no _ _ de))
    have t := guarded (each_ok t f) (both (both (yes _ _ bf) (yes _ _ df)) (no _ _ cf))
    have t := guarded (each_ok t g) (both (both (yes _ _ cg) (yes _ _ dg)) (no _ _ bg))
    have t := guarded (each_ok t h) (both (both (yes _ _ eh) (yes _ _ fh)) (yes _ _ gh))
    exact hex_ok _ t

theorem exclude_routes (n M D W m s T : ℕ) (h : testSmall A n M D W m s T && testHex A W m s T)
    (hn : ¬Short (graph n M) D) : Check.No 3 7 A := by
  obtain ⟨t,x⟩ := split_ok h
  apply Check.exact_no
  intro hc
  let a : Routes (Check.arc 7 A) (graph n M) D :=
    { col := Fin.val
      path := plan n M W m s T
      distinct := fun {u v} r e => nodiag t _ (by cases Fin.ext e; exact r)
      walk := fun h => (all_data t h).1
      avoids := fun h => (all_data t h).2.1
      bound := fun h => (all_data t h).2.2
      rev := (check_faces t x).laws.rev
      cube := (check_faces t x).laws.all }
  exact hn (Ribbon.short_motion a hc)

end Certificate
end OrientedLatticeShift

/-! Truncated distance and parent tables certify that short token loops
cannot occur. No connectedness of the graph is required. -/

namespace OrientedLatticeShift
namespace Certificate

open Trace Tokens Sites Faces

def datum (n table r x : ℕ) := table >>> (9*(n*r+x))

def depth (n table r x : ℕ) := datum n table r x &&& 7

def parent (n table r x : ℕ) := (datum n table r x >>> 3) &&& 63

def depthStep (n table x y r : ℕ) : Bool :=
  let d := depth n table r
  d y ≤ d x + 1 &&
    (d x > 3 || d x < d y || (d y < d x && parent n table r x == y))

def heightTest (n M table : ℕ) : Bool :=
  below (fun x => depth n table x x == 0 &&
    below (fun y => guard (edgeBit n M x y) (below (depthStep n table x y) n)) n) n

variable {n M table r : ℕ}

theorem inside (hn : 0 < n) (e : Edge (graph n M)) : e.src < n ∧ e.dst < n := by
  have h : edgeBit n M e.src e.dst := e.link
  simp only [edgeBit,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
  exact (h.2.resolve_left hn.ne').1.1

theorem depth_step (hn : 0 < n) (test : heightTest n M table) (hr : r < n)
    (e : Edge (graph n M)) :
    depth n table r e.dst ≤ depth n table r e.src + 1 ∧
      (depth n table r e.src > 3 ∨ depth n table r e.src < depth n table r e.dst ∨
        depth n table r e.dst < depth n table r e.src ∧ parent n table r e.src = e.dst) := by
  obtain ⟨h₁,h₂⟩ := inside hn e
  have q := (split_ok (below_ok test h₁)).2
  have k := guarded (below_ok q h₂) (show edgeBit _ _ _ _ from e.link)
  have l := below_ok k hr
  simpa only [depthStep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    or_assoc] using l

theorem height_valid (hn : 0 < n) (test : heightTest n M table) : Sparse (graph n M) := by
  intro r
  by_cases hr : r < n
  · have f := depth_step hn test hr
    have l (e : Edge (graph n M)) (h : depth n table r e.src ≤ 3)
        (k : depth n table r e.dst < depth n table r e.src) :
        parent n table r e.src = e.dst :=
      ((f e).2.resolve_left (not_lt.mpr h)).resolve_left (not_lt.mpr k.le) |>.2
    refine ⟨depth n table r,⟨beq_iff_eq.mp (split_ok (below_ok test hr)).1,
      fun e => (f e).1,?_,?_⟩⟩
    · intro e he
      have := (f e).2; omega
    intro e g eq he le lg
    apply Edge.ext eq
    rw [← l e he le,← l g (eq ▸ he) lg,eq]
  let d (i : ℕ) := if i = r then 0 else 4
  have f (e : Edge (graph n M)) : d e.src = 4 ∧ d e.dst = 4 := by
    obtain ⟨a,b⟩ := inside hn e
    dsimp only [d]
    split_ifs <;> omega
  refine ⟨d,⟨by simp [d],?_,?_,?_⟩⟩
  · intro e; rw [(f e).1,(f e).2]; decide
  · intro e h; rw [(f e).1] at h; contradiction
  intro e g _ h; rw [(f e).1] at h; contradiction

theorem fromTwo {A : ℕ} (m s T : ℕ)
    (test : testSmall A 0 0 2 6 m s T && testHex A 6 m s T) :
    Check.No 3 7 A := exclude_routes 0 0 2 6 m s T test no_two

theorem fromSeven {A : ℕ} (n M m s T table : ℕ)
    (test : testSmall A n M 7 36 m s T && testHex A 36 m s T)
    (ht : (0 < n) && heightTest n M table) :
    Check.No 3 7 A :=
  exclude_routes n M 7 36 m s T test
    (height_valid (of_decide_eq_true (split_ok ht).1) (split_ok ht).2).no_seven

end Certificate
end OrientedLatticeShift

/-! Independent of the eight open theorem files. The two conclusions below
are conditional on the precise milestone statements. -/

namespace OrientedLatticeShift

variable {d k : ℕ}

/-- Place the configuration on the slice with first coordinate zero. -/
def zeroExt (x : Config d) : Config (d + 1) :=
  fun h => if h 0 = 0 then x (fun i => h i.succ) else 0

theorem nonzero_config (hd : 0 < d) (x : FreePart d) : ∃ h, x.val h ≠ 0 := by
  by_contra! hx
  let i : Fin d := ⟨0, hd⟩
  have hi : basis i = 0 := x.property _ (by
    funext g
    change x.val (g + basis i) = x.val g
    rw [hx, hx])
  have hi' := congrFun hi i
  simp [basis] at hi'

theorem free_zeroExt (hd : 0 < d) (x : FreePart d) : Free (zeroExt x.val) := by
  intro g hg
  have h0 : g 0 = 0 := by
    by_contra h
    obtain ⟨v, hv⟩ := nonzero_config hd x
    have e := congrFun hg (Fin.cons (0 : ℤ) v)
    simp [shift, zeroExt, h] at e
    exact hv e.symm
  have ht : (fun i : Fin d => g i.succ) = 0 := by
    apply x.property
    funext v
    have e := congrFun hg (Fin.cons (0 : ℤ) v)
    simpa [shift, zeroExt, h0, Pi.add_def] using e
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun ht j

def includeFree (hd : 0 < d) (x : FreePart d) : FreePart (d + 1) :=
  ⟨zeroExt x.val, free_zeroExt hd x⟩

theorem continuous_includeFree (hd : 0 < d) : Continuous (includeFree hd) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  by_cases h : v 0 = 0
  · simpa [zeroExt, h, Function.comp_def] using ((continuous_apply (fun i : Fin d => v i.succ)).comp
        (continuous_subtype_val : Continuous (fun x : FreePart d => x.val)))
  · simpa [zeroExt, h] using (continuous_const : Continuous (fun _ : FreePart d => (0 : Fin 2)))

theorem includeFree_arc (hd : 0 < d) {x y : FreePart d} (hxy : Arc x y) :
    Arc (includeFree hd x) (includeFree hd y) := by
  obtain ⟨i, rfl⟩ := hxy
  refine ⟨i.succ, Subtype.ext ?_⟩
  funext v
  simp [includeFree, zeroExt, translate, shift, basis, Pi.add_def, Ne.symm (Fin.succ_ne_zero i)]

theorem restrict_continuous (hd : 0 < d) (h : HasContinuous (d + 1) k) : HasContinuous d k := by
  obtain ⟨R, hR, c, hc, he⟩ := h
  refine ⟨R, hR, c ∘ includeFree hd, hc.comp (continuous_includeFree hd), ?_⟩
  exact fun x y hxy => he _ _ (includeFree_arc hd hxy)

theorem reduce_to_three (hd : 3 ≤ d) (h : HasContinuous d k) : HasContinuous 3 k := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih (restrict_continuous (by omega) h)

theorem continuous_from_milestones
    (lower2 : ∀ k, HasContinuous 2 k → 7 ≤ k)
    (upper2 : ContinuousTo 2 R7)
    (lower3 : ∀ k, HasContinuous 3 k → 8 ≤ k)
    (upper : ∀ n, 3 ≤ n → ContinuousTo n T8)
    (n : ℕ) (hn : 1 < n) :
    IsLeast {j : ℕ | HasContinuous n j} (if n = 2 then 7 else 8) := by
  by_cases h : n = 2
  · subst n
    rw [if_pos rfl]
    exact ⟨⟨R7, oriented_R7, upper2⟩, fun _ hc => lower2 _ hc⟩
  · rw [if_neg h]
    have hn3 : 3 ≤ n := by omega
    exact ⟨⟨T8, oriented_T8, upper _ hn3⟩, fun _ hc => lower3 _ (reduce_to_three hn3 hc)⟩

theorem borel_from_milestones
    (lower : ∀ n, 1 < n → ∀ j, HasBorel n j → 5 ≤ j)
    (upper : ∀ n, 1 < n → BorelTo n P5)
    (n : ℕ) (hn : 1 < n) : IsLeast {j : ℕ | HasBorel n j} 5 := by
  exact ⟨⟨P5, oriented_P5, upper n hn⟩, fun _ hc => lower n hn _ hc⟩

end OrientedLatticeShift

/-! Bit matrix operations for the seven-color case tree. A relocation
copies seven masked pieces into a common matrix. A bit of any one piece
survives in the result, even if destination positions overlap. -/

namespace OrientedLatticeShift
namespace Certificate
open Check

def join7 (f : ℕ → ℕ) : ℕ :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5 ||| f 6

theorem join7_ok {f : ℕ → ℕ} {j : ℕ} (i : Fin 7) (e : (f i).testBit j) :
    (join7 f).testBit j := by
  simp only [join7,Nat.testBit_or,Bool.or_eq_true]
  fin_cases i <;> simp_all

def relocate (A mask : ℕ) (s t : ℕ → ℕ) :=
  join7 fun i => ((A >>> s i) &&& mask) <<< t i

theorem move_bit {A mask z : ℕ} {s t : ℕ → ℕ} (i : Fin 7)
    (h : A.testBit (s i+z)) (m : mask.testBit z) :
    (relocate A mask s t).testBit (t i+z) := by
  unfold relocate
  apply join7_ok i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
  simp [h,m]

def transpose7 (A : ℕ) :=
  (relocate A 282578800148737 id (7*·) ||| relocate A 282578800148737 (7*·) id) &&& 562949953421311

theorem swap_bit {A : ℕ} (a b : Fin 7) (h : A.testBit (7*a+b)) :
    (transpose7 A).testBit (7*b+a) := by
  have m (i : Fin 7) : (282578800148737 : ℕ).testBit (8*i) := by fin_cases i <;> decide
  have small : (562949953421311 : ℕ).testBit (7*b+a) = true := by
    have hmask : ∀ i : Fin 49, (562949953421311 : ℕ).testBit i = true := by decide
    exact hmask ⟨7*b.val+a.val,by omega⟩
  rw [transpose7,Nat.testBit_and,small,Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
  rcases le_total a.val b.val with l|l
  · left
    let i : Fin 7 := ⟨b.val-a.val,by omega⟩
    have s : id i.val + 8*a.val = 7*a.val+b.val := by simp [i]; omega
    have t : 7*i.val + 8*a.val = 7*b.val+a.val := by simp [i]; omega
    rw [← t]
    exact move_bit (s := id) (t := (7*·)) i (s.symm ▸ h) (m a)
  right
  let i : Fin 7 := ⟨a.val-b.val,by omega⟩
  have s : 7*i.val + 8*b.val = 7*a.val+b.val := by simp [i]; omega
  have t : id i.val + 8*b.val = 7*b.val+a.val := by simp [i]; omega
  rw [← t]
  exact move_bit (s := (7*·)) (t := id) i (s.symm ▸ h) (m b)

def image7 (p x : ℕ) := ((p >>> (4*x)) &&& 15) % 7

def permute (p A : ℕ) : ℕ :=
  let u := relocate A 127 (7*·) (fun i => 7*image7 p i)
  relocate u 4432676798593 id (image7 p)

theorem permute_bit {A : ℕ} (p : ℕ) (a b : Fin 7) (h : A.testBit (7*a+b)) :
    (permute p A).testBit (7*image7 p a+image7 p b) := by
  have m (i : Fin 7) : (127 : ℕ).testBit i := by fin_cases i <;> decide
  have n (i : Fin 7) : (4432676798593 : ℕ).testBit (7*i) := by fin_cases i <;> decide
  have k := move_bit (s := (7*·)) (t := fun i => 7*image7 p i) a h (m b)
  rw [Nat.add_comm] at k ⊢
  exact move_bit (s := id) (t := image7 p) b k (n (numbering 7 p a))

def turnTarget (p : ℕ) := bit p 28 == 1

def label (p : ℕ) (a : Fin 7) := if p = 0 then a else numbering 7 p a

def arranged (p A : ℕ) := if p = 0 then A else permute p A

def shifted (p A : ℕ) :=
  if turnTarget p then transpose7 (arranged p A) else arranged p A

def testPart (A x y B p : ℕ) : Bool :=
  x < 7 && y < 7 && ((p == 0 || each (fun i => image7 (p >>> 29) (image7 p i) == i)) &&
    shifted p (A ^^^ (1 <<< (7*x+y))) == B)

variable {A B C x y p : ℕ}

theorem inject_label (ht : testPart A x y B p) : Function.Injective (label p) := by
  have h := (split_ok (split_ok ht).2).1
  rw [Bool.or_eq_true,beq_iff_eq] at h
  by_cases e : p = 0
  · simp only [e]
    exact fun _ _ eq => eq
  have l (a : Fin 7) := beq_iff_eq.mp (each_ok (h.resolve_left e) a)
  intro a b hab
  simp only [label,if_neg e] at hab
  have k : image7 p a = image7 p b := congrArg Fin.val hab
  exact Fin.ext ((l a).symm.trans ((congrArg (image7 (p >>> 29)) k).trans (l b)))

theorem arc_iff (a b : Fin 7) : arc 7 A a b ↔ A.testBit (7*a+b) = true := by
  simp only [arc,bit,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem arranged_bit (p : ℕ) (a b : Fin 7) (h : A.testBit (7*a+b)) :
    (arranged p A).testBit (7*(label p a).val+(label p b).val) := by
  by_cases e : p = 0
  · simpa [arranged,label,e] using h
  simp only [arranged,label,if_neg e]
  exact permute_bit p a b h

theorem test_sound (ht : testPart A x y B p)
    (a b : Fin 7) (h : arc 7 A a b) (e : ¬(a.val = x ∧ b.val = y))
    :
    if turnTarget p then arc 7 B (label p b) (label p a)
    else arc 7 B (label p a) (label p b) := by
  obtain ⟨bounds,ht⟩ := split_ok ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
  have h' := (arc_iff _ _).mp h
  have q : 7*x+y ≠ 7*a.val+b.val := by omega
  have k : (A ^^^ (1 <<< (7*x+y))).testBit (7*a+b) := by
    rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false q,Bool.xor_false]
    exact h'
  have l := arranged_bit p a b k
  rw [← beq_iff_eq.mp (split_ok ht).2,shifted]
  split
  · exact (arc_iff _ _).mpr (swap_bit _ _ l)
  exact (arc_iff _ _).mpr l

end Certificate
end OrientedLatticeShift

/-! Deletion of an unused color and reversal of all arcs. -/

namespace OrientedLatticeShift
namespace Certificate

open Check

def drop (v i : Fin 7) : Fin 6 :=
  ⟨if i.val < v.val then i.val else i.val - 1, by split <;> omega⟩

theorem drop_inj {v i j : Fin 7} (hi : i ≠ v) (hj : j ≠ v) (e : drop v i = drop v j) :
    i = j := by
  have h := congrArg Fin.val e
  simp only [drop] at h
  split_ifs at h <;> omega

theorem unused {A : ℕ} (v : Fin 7)
    (h : (∀ i, ¬ arc 7 A v i) ∨ (∀ i, ¬ arc 7 A i v)) : No 3 7 A := by
  rintro R ho he ⟨c,hc,hc'⟩
  have skip (x : FreePart 3) : c x ≠ v := by
    intro eq
    rcases h with h|h
    · exact h _ (eq ▸ he _ _ (hc' x _ ⟨0,rfl⟩))
    have e : Arc (translate (-basis 0) x) x := by
      refine ⟨0,Subtype.ext ?_⟩
      funext g
      simp [translate,shift]
    exact h _ (eq ▸ he _ _ (hc' _ _ e))
  let Q (a b : Fin 6) := ∃ i j, i ≠ v ∧ j ≠ v ∧ R i j ∧ drop v i = a ∧ drop v j = b
  have ok : Oriented Q := by
    constructor
    · rintro _ ⟨i,j,hi,hj,e,rfl,q⟩
      obtain rfl := drop_inj hj hi q
      exact ho.1 _ e
    rintro _ _ ⟨i,j,hi,hj,e,rfl,rfl⟩ ⟨p,q,hp,hq,l,u,w⟩
    obtain rfl := drop_inj hp hj u
    obtain rfl := drop_inj hq hi w
    exact ho.2 _ _ e l
  have six : HasContinuous 3 6 :=
    ⟨Q,ok,drop v ∘ c,(continuous_of_discreteTopology (f := drop v)).comp hc,
      fun x y e => ⟨_,_,skip x,skip y,hc' _ _ e,rfl,rfl⟩⟩
  have := plane_lower 6 (restrict_continuous (by decide) six)
  omega

def reflect {d : ℕ} (x : FreePart d) : FreePart d :=
  ⟨fun u => x.val (-u),by
    intro g e
    have h : -g = 0 := by
      apply x.property
      funext v
      have l := congrFun e (-v)
      change x.val (-(-v + g)) = x.val (- -v) at l
      simpa [shift,add_comm] using l
    simpa using h⟩

theorem flip {d k : ℕ} {R : Fin k → Fin k → Prop} (hc : ContinuousTo d R) :
    ContinuousTo d (fun i j => R j i) := by
  obtain ⟨c,hc,h⟩ := hc
  have hr : Continuous (reflect (d := d)) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    exact (continuous_apply (-v)).comp continuous_subtype_val
  refine ⟨c ∘ reflect,hc.comp hr,?_⟩
  rintro x y ⟨i,rfl⟩
  apply h
  refine ⟨i,Subtype.ext ?_⟩
  funext v
  simp [translate,reflect,shift,neg_add_rev,add_comm]

variable {A B C x y p : ℕ}

theorem half (ht : testPart A x y B p) (h : No 3 7 B)
    {R : Fin 7 → Fin 7 → Prop} (ho : Oriented R) (hi : ∀ a b, R a b → arc 7 A a b)
    (hne : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)) : ¬ContinuousTo 3 R := by
  rintro ⟨c,hc,he⟩
  let f := label p
  have inj : Function.Injective f := inject_label ht
  have landed (a b : Fin 7) (r : R a b) :
      if turnTarget p then arc 7 B (f b) (f a) else arc 7 B (f a) (f b) :=
    test_sound ht a b (hi a b r) (hne a b r)
  let T (i j : Fin 7) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  have ot : Oriented T := by
    constructor
    · rintro _ ⟨a,b,h,rfl,e⟩
      exact ho.1 _ ((inj e) ▸ h)
    rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
    obtain rfl := inj e
    obtain rfl := inj e'
    exact ho.2 _ _ h l
  have ct : ContinuousTo 3 T :=
    ⟨f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩
  by_cases e : turnTarget p = true
  · apply h (fun i j => T j i) ⟨ot.1,fun a b => ot.2 b a⟩ _ (flip ct)
    rintro _ _ ⟨a,b,r,rfl,rfl⟩
    simpa only [e,if_true] using landed a b r
  apply h T ot _ ct
  rintro _ _ ⟨a,b,r,rfl,rfl⟩
  simpa only [if_neg e] using landed a b r

theorem fork (x y p q : ℕ) (hb : No 3 7 B) (hc : No 3 7 C)
    (hs : testPart A x y B p && testPart A y x C q) : No 3 7 A := by
  intro R ho hi
  by_cases he : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)
  · exact half (split_ok hs).1 hb ho hi he
  push Not at he
  obtain ⟨a,b,h,rfl,rfl⟩ := he
  apply half (split_ok hs).2 hc ho hi
  rintro s t e ⟨es,et⟩
  obtain rfl := Fin.ext es
  obtain rfl := Fin.ext et
  exact ho.2 _ _ h e

end Certificate
end OrientedLatticeShift

/-! Check the two-path equations only at actual arcs. -/

namespace OrientedLatticeShift
namespace Certificate
open Check

def balance (A W : ℕ) : Bool :=
  let r := arcBit 7 A
  let w := fun x y => bit W (7*x+y)
  each fun a => each fun b => guard (r a b) <|
    w a b ≤ 1 &&
      each fun c => guard (r a c) <|
      each fun e => guard (r b e && r c e) <|
        w a b + w b e == w a c + w c e

theorem balanced {A W : ℕ} (h : balance A W) :
    Energy.Binary (arc 7 A) (weight W) := by
  dsimp only [balance] at h
  have step (a b : Fin 7) (e : arc 7 A a b) :=
    split_ok (guarded (each_ok (each_ok h a) b) (yes a b e))
  constructor
  · exact fun a b e => of_decide_eq_true (step a b e).1
  intro a b c d ab ac bd cd
  have k := guarded (each_ok (step a b ab).2 c) (yes a c ac)
  have l := guarded (each_ok k d) (both (yes _ _ bd) (yes _ _ cd))
  exact beq_iff_eq.mp l

def testTime (A W i r z m : ℕ) : Bool :=
  let read := fun p x => (p >>> (4*x)) &&& 15
  (m == 2 || m == 3) && each fun a => each fun b =>
    guard (arcBit 7 A a b && bit W (7*a+b) == i) <|
      read r a ≤ read r b && (read r a != read r b || read z b == (read z a + 1) % m)

theorem clock_valid {A W i r z m : ℕ} (h : testTime A W i r z m) :
    Energy.Clock (arc 7 A) (weight W) i (entry r) (entry z) m := by
  dsimp only [testTime] at h
  obtain ⟨e,h⟩ := split_ok h
  refine ⟨by simpa using e,?_⟩
  intro a b ab w
  have k := guarded (each_ok (each_ok h a) b) (both (yes _ _ ab) (beq_iff_eq.mpr w))
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at k
  exact ⟨k.1,fun eq => k.2.resolve_left (not_not.mpr eq)⟩

theorem fastEnergy {A : ℕ} (W r z m s u n : ℕ)
    (h : balance A W && testTime A W 0 r z m && testTime A W 1 s u n) :
    No 3 7 A := by
  obtain ⟨h,t⟩ := split_ok h
  obtain ⟨b,q⟩ := split_ok h
  exact fromEnergy (by decide) W r z m s u n ⟨balanced b,clock_valid q,clock_valid t⟩

end Certificate
end OrientedLatticeShift

/-! All terminal certificates and the binary case split on seven colors.
Every node is proved from the indicated earlier nodes by kernel reduction. -/

namespace OrientedLatticeShift.Seven
open OrientedLatticeShift.Certificate OrientedLatticeShift.Check

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem c0 : No 3 7 278146123350144 := unused 0 (by decide +kernel)
theorem c1 : No 3 7 139066492371072 := unused 0 (by decide +kernel)
theorem c2 : No 3 7 207792445112448 := unused 0 (by decide +kernel)
theorem c3 : No 3 7 277602843541632 := unused 0 (by decide +kernel)
theorem c4 : No 3 7 260010658545792 := unused 0 (by decide +kernel)
theorem c5 : No 3 7 138926940012672 := unused 0 (by decide +kernel)
theorem c6 : No 3 7 242961877221504 := unused 0 (by decide +kernel)
theorem c7 : No 3 7 277871304294528 := unused 0 (by decide +kernel)
theorem c8 : No 3 7 278144001163392 := unused 0 (by decide +kernel)
theorem c9 : No 3 7 139064370184320 := unused 0 (by decide +kernel)
theorem c10 : No 3 7 138789559386240 := unused 0 (by decide +kernel)
theorem c11 : No 3 7 172065959624832 := unused 0 (by decide +kernel)
theorem c12 : No 3 7 269075211280512 := unused 0 (by decide +kernel)
theorem c13 : No 3 7 129993466372224 := unused 0 (by decide +kernel)
theorem c14 : No 3 7 242893157748864 := unused 0 (by decide +kernel)
theorem c15 : No 3 7 139264119722112 := unused 0 (by decide +kernel)
theorem c16 : No 3 7 278075281690752 := unused 0 (by decide +kernel)
theorem c17 : No 3 7 139536816590976 := unused 0 (by decide +kernel)
theorem c18 : No 3 7 138995650711680 := unused 0 (by decide +kernel)
theorem c19 : No 3 7 138791136446592 := unused 0 (by decide +kernel)
theorem c20 : No 3 7 68437458208896 := unused 0 (by decide +kernel)
theorem c21 : No 3 7 138789563450496 := unused 0 (by decide +kernel)
theorem c22 : No 3 7 242824442856576 := unused 0 (by decide +kernel)
theorem c23 : No 3 7 138790603900032 := unused 0 (by decide +kernel)
theorem c24 : No 3 7 242418593219712 := unused 0 (by decide +kernel)
theorem c25 : No 3 7 138789555192960 := unused 0 (by decide +kernel)
theorem c26 : No 3 7 103605317321856 := unused 0 (by decide +kernel)
theorem c27 : No 3 7 260553938322048 := unused 0 (by decide +kernel)
theorem c28 : No 3 7 260010658513536 := unused 0 (by decide +kernel)
theorem c29 : No 3 7 278008684888704 := unused 0 (by decide +kernel)
theorem c30 : No 3 7 138926939980416 := unused 0 (by decide +kernel)
theorem c32 : No 3 7 139065418859136 := unused 0 (by decide +kernel)
theorem c34 : No 3 7 139066484081280 := unused 0 (by decide +kernel)
theorem c35 : No 3 7 242961877189248 := unused 0 (by decide +kernel)
theorem c36 : No 3 7 277602835251840 := unused 0 (by decide +kernel)
theorem c37 : No 3 7 139064370152064 := unused 0 (by decide +kernel)
theorem c38 : No 3 7 242824438760064 := unused 0 (by decide +kernel)
theorem c39 : No 3 7 139195400733312 := unused 0 (by decide +kernel)
theorem c40 : No 3 7 278006562701952 := unused 0 (by decide +kernel)
theorem c41 : No 3 7 139468097602176 := unused 0 (by decide +kernel)
theorem c42 : No 3 7 138790599803520 := unused 0 (by decide +kernel)
theorem c43 : No 3 7 207791363342976 := unused 0 (by decide +kernel)
theorem c44 : No 3 7 277601761772160 := unused 0 (by decide +kernel)
theorem c45 : No 3 7 172065959592576 := unused 0 (by decide +kernel)
theorem c46 : No 3 7 225300972720768 := unused 0 (by decide +kernel)
theorem c47 : No 3 7 207722643870336 := unused 0 (by decide +kernel)
theorem c48 : No 3 7 121198951418496 := unused 0 (by decide +kernel)
theorem c49 : No 3 7 103744270912128 := unused 0 (by decide +kernel)
theorem c50 : No 3 7 138790062934656 := unused 0 (by decide +kernel)
theorem c51 : No 3 7 207249660594816 := unused 0 (by decide +kernel)
theorem c52 : No 3 7 225094877202048 := unused 0 (by decide +kernel)
theorem c53 : No 3 7 121197370164864 := unused 0 (by decide +kernel)
theorem c54 : No 3 7 277731747710592 := unused 0 (by decide +kernel)
theorem c55 : No 3 7 207516548351616 := unused 0 (by decide +kernel)
theorem c56 : No 3 7 273677235179712 := fastEnergy 4160 1188438 135168 3 107374165 0 2 (by decide +kernel)
theorem c57 : No 3 7 134530470561984 := fromSeven 31 149282556862545237485253706192842937896012731925384493245897332424517907401816970507753564181804143174010132857034768972255751822536950831190825337644709602921958771367869483480139229625347960030515706351412219400034814291410391461410787939761111524728641275162672380755865744412016640 43 929 758594729270672888135895417226238569977626036085061052287304457931532771281235465873226899014133152747889348245677677945716090523865862572162707286053170961113493663752945325781451948185153686580085588888727537689501735635473215781019387447344163715133623420187289548628563932421619170879328556554275128955136764210565528716050053056617173474735551386725050373430074276973460257696369444650519712787537582417481106601527929778027572145806677375948431388970057728 77433798879155333689027251001602671972252994306645843801184390850540352185811137942844065757523186397319103174776169536848724676816405071590417476651152306298054375706116824479666180114579415328600693624919491608647188218688706717913913618074293941661811868333719610630709298054262715558752170363590398011193531275250407845941476150119597385527196162497093227954177250568079640387033173987262282614047793818904280458253666784293244783269186615378006918212679360277510611561949420967164406664737421294486603844463218566830851479698388048889471695629269667195039689139818648622865601292451854917555499275597498951705134543434222244005016514570449568940737943553755250142459873995703401022441623341536429530153886501640991857490190782346178508292464647100710489947279140668926283446036260790841321356058888111893650900200894511154784259530566157628802129014796517440980415451963508214605490585185392546475152708392660769607341842809784685787041148383984711466759617981478114688903885496821987002283805639224974277920813194160925369277690970823102172456096276838848950645739064993937088631626284750228559613021479291676235839367321297005511843045351982587111138264056859618050032386395219626547924540324852890586232648657100752574497057643685908889443868122852164696354794650823067572527203468789790843506506583164242728143934432978263847315759721941428420374775645954391054578711974056063731523895347222315611018721944203524305375776342645045535945258310403361513868638136848476322508013502020959837429222152497137189464899739260046911676218277405424914404841244610003822948159769861734724185368018258508900512133607673541725731486451640618807965983793867852703596111047177171171162761027985018486067818192448468897769959952185697717857107017626204634494639877272339160399908457339566517763476906747405016593849992296411587891851403748111533926536969765734866239883426021477246980964201313732323474391214574778320597563630704050789295872555213913670683355593827507652421021924734584667975034421065557919590331004406474297905240783625788859994622959816262643106757104943878038761823963131070211783014118365982300515787387310831117300794790791352016330503791555725825075604617486143584383946937012757241908556030751979828105854202000821960647218150184319528814526098389357168233647196971107144849615512904954861250923780536775890643073698927989804645459603250174265249383601419353513922346697479080705543590015223440815738785316726637059372590982528514584389717515769492755706396815245722993756755934029069740293411444367075624842229194689718118522504033379027392806860131411552157064158452854636162320384 (by decide +kernel) (by decide +kernel)
theorem c58 : No 3 7 238022127962304 := fastEnergy 134219840 2179926 0 2 107370069 0 2 (by decide +kernel)
theorem c59 : No 3 7 273610638377664 := fastEnergy 524352 1193286 0 2 107373925 0 2 (by decide +kernel)
theorem c60 : No 3 7 273748068549312 := fastEnergy 64 1192758 8448 3 107374181 0 2 (by decide +kernel)
theorem c61 : No 3 7 273204788740800 := fromTwo 43 67 224326976439595644085144435456847165257035382664420910949958964731707400 (by decide +kernel)
theorem c62 : No 3 7 255612603744960 := fromTwo 43 107 855662370603924869938901363469005903162102750298594663907090006016 (by decide +kernel)
theorem c63 : No 3 7 273608516190912 := fromTwo 43 115 138035769434144624397750654615980307919727564162799863495594344062124544 (by decide +kernel)
theorem c64 : No 3 7 134528885211840 := fromTwo 43 6 742347206168690019848689464586299394790545949056 (by decide +kernel)
theorem c65 : No 3 7 273203715261120 := fromTwo 43 73 915227642273498038482665793719590117788910556132797081669170078665922314632 (by decide +kernel)
theorem c66 : No 3 7 273333701199552 := fromTwo 43 82 797089243192870442453635248130534606748722059208460108288 (by decide +kernel)
theorem c68 : No 3 7 139571176325280 := fastEnergy 32 16917078 135168 3 107374181 0 2 (by decide +kernel)
theorem c69 : No 3 7 269313548411040 := fastEnergy 8224 1188438 135168 3 107374165 0 2 (by decide +kernel)
theorem c70 : No 3 7 139502456852640 := fastEnergy 4128 16917078 135168 3 107374165 0 2 (by decide +kernel)
theorem c71 : No 3 7 103847349635232 := fromTwo 43 10 220855883097298048860437390859370388115315361066132040905967652409704968 (by decide +kernel)
theorem c72 : No 3 7 207757540247712 := fastEnergy 18253611040 1389126 0 2 107243109 0 2 (by decide +kernel)
theorem c73 : No 3 7 68677909268640 := fastEnergy 13262898905088 70345986 0 2 72758374 0 2 (by decide +kernel)
theorem c74 : No 3 7 260519578583712 := fastEnergy 1048608 1193286 0 2 107373925 0 2 (by decide +kernel)
theorem c75 : No 3 7 139435860050592 := fastEnergy 524320 16921926 0 2 107373925 0 2 (by decide +kernel)
theorem c77 : No 3 7 139572225000096 := fromTwo 43 239 1033853996606337626451034182740411551242520458569202405079487362510365159432 (by decide +kernel)
theorem c78 : No 3 7 139031059120800 := fromTwo 43 407 904846553062999800100862420040770329690157077403162050406413993025933967360 (by decide +kernel)
theorem c79 : No 3 7 139298479424160 := fromTwo 43 392 57896044618658303399867417672873903596872642354986933591592793252139236364288 (by decide +kernel)
theorem c80 : No 3 7 139030010413728 := fromTwo 43 122 14355632401530060761516832058982366364054976767859135038789387537415668288 (by decide +kernel)
theorem c81 : No 3 7 121437825417888 := fromTwo 43 57 904625697179905715150971637453434489316699644226573307004922265320812445696 (by decide +kernel)
theorem c82 : No 3 7 139433737863840 := fastEnergy 655392 16983366 0 2 107373669 0 2 (by decide +kernel)
theorem c83 : No 3 7 207757003604640 := fromTwo 43 2 904625698009031110095105860737658292894506834278231805274323996566301474816 (by decide +kernel)
theorem c84 : No 3 7 139028936934048 := fromTwo 43 128 1033605587657746500468444959676960744166222634746309189843703359600775397952 (by decide +kernel)
theorem c85 : No 3 7 68677372625568 := fromSeven 31 149282556862545237489347251214869017356404255157239103024295649491473338978281711523336383302228847132033646705392472460603545083653283392291532195900319301737028501471033394885862224110484256160778923776535084088407095331584711963739602105169295653018409694091551634161695656861794304 53 532 43173030849008339436346310972221321904850759840642419066208355044806534797796924068886159137716651891148981465751755072684487056734045524458443164411409935380217295240286430305542978928908404797993874091644273332032866362930256429110192941141814398523288089746618949541552976771911501309283322287233060802198018366853958016439473599112139282381956581896438640284742948362459064803091065671102623368862419014216073685496153214241381006179738368839304318511848810897962662622698929741622166538211314676545189053655296511851197151651458077924705795038878430360370084315136 77573187669977205262607643907977059572012923075055283131577383249236547946402244079397833118180426223579346055191426497566125453838543805569908094073860160939953744042930668235258752290062378387355665457974397669788688268567898180647569729352072825785167033437952143836829974388359247847469591910269299982656059779786460805568476428636905154002201016468089325098050099041783146861728318598408270773285029807769642880004028386737011488016016401144825147153629950467360243857881211156184066072114330396478856338343830657535789886278061864982725724479560262080523984188002552066504056364430272818920361117477169419957516709799500803704455913581012827052041435815528925556060867582906282164145005684957052218487525028770117898629768371037484605774144529338078422806395858861276746031198439881086911700320911421218401027142468965896326250774687314818975586547893752394373196552316044336491171494728425468532009472082520840984037804152414157732455699824100894943617035664375598466948967279404892418762685183365678914691075211264831062678651749225765424343007537110111371178775123275807879564156623084036748998484967818469285311032532571935393346984070959678594099593278732006503452427317485452110276013879079291998863912705479431382067762390891264832721970270844355570841560869897779965348033163224263310529354024560461106481392823633428688630045206979447364149863273574572724604015747382386206858398847789622116624459668037666951418579141817626179054552004546814280368179151550500836540663245687772496585822583290557588744780775898989924510202603170701153450460782479367522453373252473748698794326288071122103630283992267173203607127448993405755980768071302757455928186243269803120765943826934159828682265718061056244623233193137456375565689113494480557298687576561357694457426242105798973962085858632077920748395690952673095958088206728391530340257373407610503283951932371742218042815677517678998323809612493727260694615676569686853504893723599196842711184963428543169623924367485294918793539462060110502710050489330213178445591845165444605891064405932943479927668500203431513263757381272602043195167941614649073022945738836379345159359934143501476194081248990454077765497873812819364286639701556350682974652278170203954685824675478117003038741512132948791272170488983758349064608894031215952914375217663308746572791019112834967381467988647516820768847369942577704801581710850667750101442664644497803778394159475721004121575357159505178658830501897268562145025643615744429799341255696174216057846345267529666088917250239974294835229582632541516882280303251572078746710342860895071373558274960207744337920 (by decide +kernel) (by decide +kernel)
theorem c86 : No 3 7 69149819032224 := fromSeven 30 64992899464112889552361515377772379300233157634534758578255402680462798589285590721864992841131253372976466908273462360967396576262944792953127334593899708021156337457427578342496502974186181040626658881291540132369872160034320940530801032834659174751604563888865280 53 284 452492537201930305236016871614157432820055278480232304582666639756633135198714524982176715790583829265149193107611631792451237293767117394719643582983478460234484326501337286386492001011719316977904442836556075801495366349887266674865198814083623388612709752707125086320675538281515995295332097219618489431264571630987333797137449719330581342415233880376835897567806942833322647417124598926963304394712342097283660950852427698180385279043336658616321524468508685115451358221518848656748216014343575840438008601723702109333530318995746193768918323864 42096161539635525943731702203226845163135896595274919913180577085942938883618378936656861605552333506641829920523750669330602111796598224584353189706619265563940565387491663045577792807102791293794576362561916283048435038570252425258470179261715575401624692223930461252222678027166355499625592246758751161380804507358374209535522780336945447855043241371132051817998654075755560902357733963233403807776296898384801068287177749728733258756626193198697155649592120876770440053797547852676705196602107910682468849756559909776791864476171207356102159088809385522251181511299679261538850540370705578312938506767592097876267433497880199071271734492533084404265201223949494203349987010462095562042969185090736341842449124362069580775375099753733347697940248824033475597458276217401801594850007454649861003302544764234741103041041738414538061924538412449869211555321950349103558203594359254408439069694390472649544175754797074784149938773397650899180585894316836927288307011189802595092303926188110059564181051674463841660609021423612256353088948496060562463123738515262012217408822099465362162700129072907930952551003466788981741618132669399859902901987168694027208975450234539242725356893371327347783640028121419073430507019086660371786136728679785307038758880850341239377525164611725685557417077362134532929910001071431008828889826609539596666732340190849216086405488552475630433520447627282762948095436238906945767665087910959827548361284101650891473541860597972913606097446860262257609198774690967445019460082114746732055043777918784680283284697931622992719867663996968625495485737836667259969573462077975381301872306020965096085844465908619675162694688845701709680212110186229370476116260303986233794428374019089000758942463861632905813665762162673256801862092313058120570482083421048485171927054044925262297114165927235526398376806863917732868514751256715524992187194077349933773659673407733438928341285056089064012524313242043909738390344252998155857828697994047837563400136233638892132346121024520838776820910036296861689939833229886338970937264956575808738548133338562935692859775978757680459639463228036693611510363603917665271852948679845545722190231774703313845659401746691132357958991947096352744231387084710977237031925422985271930846329638360124041274047861109788526723117999450925592006762724392852117993722834511972680652820818691549705895639460396131808122029676085367700531442157621690331892846991533131768121013191343867904 (by decide +kernel) (by decide +kernel)
theorem c87 : No 3 7 172574342793888 := fromTwo 43 57 918763924557934050134230547259386581280207028956051772921455531494165446656 (by decide +kernel)
theorem c88 : No 3 7 138755703196320 := fastEnergy 2405185880064 6504981 0 2 104224358 0 2 (by decide +kernel)
theorem c89 : No 3 7 68676835756704 := fastEnergy 25769803808 17113638 8448 3 107243109 0 2 (by decide +kernel)
theorem c90 : No 3 7 68943723513504 := fromTwo 43 266 904629148039706172028736592860548695727860988154440668797470696227750281216 (by decide +kernel)
theorem c91 : No 3 7 135104410341600 := fastEnergy 4192 16917078 135168 3 107374164 0 2 (by decide +kernel)
theorem c92 : No 3 7 134631963902688 := fromTwo 43 59 904625697166738464816316464302414886482315584218346959558972082993246502912 (by decide +kernel)
theorem c93 : No 3 7 135035691352800 := fastEnergy 655456 16983366 0 2 107373668 0 2 (by decide +kernel)
theorem c94 : No 3 7 203358957093600 := fromSeven 33 12699555445072856504537846939578967082695063734449582366410122335382982592350075399651754985800963953729560675621511112268159556657331565116085901358243524536666934393097855231082737662792909401667157415032227482310874686330840109309652637869142759967090569086550126508428799019316036617521840014174382110201005189972033536 43 31 13779494312522338301452121810362966320686938194917906700851723144448043609749140564376818071723302098505158110071770376176845831763247092815501375554030504367293956753861827285030559080684150790335165337189823503020177261420843588934582215410387520755125189877696375531358439606879388511832377186598961015128898011769935548094337201134220940154853757291817003467713840468510885256557586225331023077643538461587128451690721130477625695464417884582707200 4745315819492709697798592936919008570226877427481314328894855047388155347333826685511223764448486073021408109207432182439745885186844798536187558191862888959028883896438954271046717826819941596756566700000369159244248959913080049687402388204715966974691594690733876020847027084370210578325039237953533789779162052634002954926009782749273960961915675390639652903344917637188201208942833131823410937267772299648532067885845993808234040999685880429257462253923578956092137167228875927621068451110282396392690379545524211572725476128586449419575642102565766022964559630311193218181080910688398063256212175287616540348745380543966007458901055664014969629773539865607103590509981395137735329799181737019564524325037768326193690816102477975303306927971059494174238041973029935685087477766227061394763227756340063933074228472614159161181229034382785637451333650117841102385532949067074754468866848113515835148920089804183553993288488336621693482842986669465040002734033118364986043382962606255474871551046389179629669019887391936415850581955244247568584217247633953184221025571024819510469969358957071749668307101185505541223407151608242425615783229792033710501421973772431216380236363035785215025304328543636644318910654912068405789060583128765952709414755643084537812610322940108123931610039296430097175950547572821664949266708023521308226762257221576812073080922323315346129829233522948701595385746603074248341061310076952204249433867764145675182130450467214656274942939440828649192602993432816365150270266606819620269804452868727737988250960258280799696040836137012695192578633924403341571212865052759292716329857653090472090929059472051251071245210197311319591215168684996301962330457155872033545193582785949596102784201422790527733758223068164148727042733643711107856936019853841797557137523427527293480859071913415705773022964689321077775957320881172309772216379206230194798783774516398537269254380509855363565127950960744607079808537992636831936331730331090715824229511905027693615959373769301139662348282261412605846845920738493030672853542455038157072037666817976845255105621047833334582631146821158839008331210736367937359207327255804553504404230996399563096599634648770227883092358663298876912886506590763226525353793767130179613012058032919388674173367800820713371307050765498183435464735724339268417657474826529922138689036891469728410358039585963873620272085969344732475432080458048131301451766952546801511130584110049029218910675698387123093848359620451393760435341781707087875793289008861916662704171178715028324709444400437602289944993709320914932944578646597958167127351051869811960636548382178924245053868781318615101138615856590665942324638160321822601612884049944675323207333069379993594927593829749182892295435667104154822249490998987205179378302313288477941074637022774533409537958553440209180347227627424354515392408884703829200247692322638944127520584711045636214677753943454559007271882179549366868192774264612867060810524919808 (by decide +kernel) (by decide +kernel)
theorem c95 : No 3 7 134357656685280 := fastEnergy 2405185880128 6504981 0 2 104224357 0 2 (by decide +kernel)
theorem c96 : No 3 7 68437726642320 := fromSeven 27 12119353764290344794683932046663531322001493304762806052560756088014236984979618004912424995227301205065308939265229208517656924730827071985237620579208349434367722498424744942005460759744562149293064523454303191040 43 137 1022820444425554877192139776340450804511257900255116799858935595550125686689442236552578768179338920012039402367053282028504412453656657431001789424755715824028327026574956839099924809050193370354605640421167087366343662668494388515473535131540922098549375385761974803465145276091792727926255145086933830005814158298060785127228005675255050093396579306423051778596982561667414663673026003699567684312346157353160546259208403515607638222594474333875053539354476544 174662477571048581292433415418310629611651556772320173494420472529766797611342543463333134573984901144831890125994663167423977418656721053047994748442924721283781930437697221538112524899174770576282803025770515282478795341559836147912423139180355037234236207815028032512292205536296461373202637575060658770243247360218654739324519797347947437762900975989226333124140054248266740923411020702045731967149657182010964087383328055634625806540027748213005441742308476997502414380672057281928203387769830539561296021951392333329192019600249545506153673032228821237954431716026366089443829927700942250056419152311209814608804080621520852572061577658341041349510145624643039255108385534418455768611374987038196136923204091022437524419758377970300026810724402306260446552798559310887379206460322175542136453014568992782483046762517377916822032732781060396038394692214798862777701657072604701089626176812808382362756762538955491745318111608130607653007865163580691046925708003120830627318851397876395379746774255925954781987585290700268438288060546262561410043825778372045750959788671846813370692948862750989532747565793820727256344329026798385704301037274053946200416519014393291812992662372324141973840352152866949318256703253010800074538078200192516620800680781965535784030331536858793480039225504505879057225142639213801243715871378838840182260972895085008615200074662450379308472963932732085813828896550986690084517971915987262507514114669849712881657138139432210662014962121232090872649370432596823277289973962221250021418520111451811285411092010607110884199682765784725016768765382281083667900941249026099505296632713292362865387384175750094057588864966771555889829859412850023373390990469128210569598223007350314549970926535266422457307227284969208707200825491000162143937330205555640716545655222271856376419106414935868212084200144011900973476277042338406057467777705390877917671799646813528573161286134838537049762428386328917112530416683401888862193163010220693254047744 (by decide +kernel) (by decide +kernel)
theorem c97 : No 3 7 207723448946832 := fromTwo 43 3 14136934156458831037760543544952364176814524833435010777164261813506830336 (by decide +kernel)
theorem c98 : No 3 7 68576684329104 := fromSeven 24 31135190960797006434861986904144697229282310958464584774831962646377333880638212845309725548280201413680981473957905318357981663961927157019048589027453621228461904367616 61 655 178604430057132057911563434366064904615018052809965627293758982828873350714699307556805669275277306367967818550495895232359485122146978971895235090566401328293588255574009390561960974090261780372117877839278647524472577178097693463746634792569340237338348969698171878254345512984026258253752911086030254395964983088831032261896538402825270773729116298936331646568152177405015349205269454283283942637706347926566074705172815993574798871568253692371562785140279842469540602607748353114304029709342611259102621766996851816015453912420760004512982772671639091239088151055248212474329039081192087766654885253952529875539025645104054461792256 662905895341374451121908178107341426884015505718329498348884626558691951764236512511670569416199106651898647844607667552445428427797127666566936923154472623310515609293710917107326887487427447666329625597325562147731290595940564124802363896687082859731649478649273237954791131878036885492508715887633264437790732058177922598495475206380450083389223633563793795215076822940611202999414364954681746247518629898748092023243325205997197158826356062893772232149328103480161465750125865291224932807842677620491680439818793644427528379455960233373832799181572806820131576235837850410451292884185882687486198933891385978532147672527765251882066502770735546215145061080833609837548424431014354943408324682375148202535121489768667442776968882849859898337873893254808601414422590527259234389826594598266973613976048217896506994905199116491894706329466317988113971501535820015146203129767017262025831068936336566643956120195421920876322853655873080513203596404815567340482361155291269845821533272177073522874818416867101496138991275889202915382402227144448323781411294182624019950330651507428411058259385729927705354349560902207025940808748936905709512319359809125867065127422223918747257864477579145449936233530023145708565811830004656805900037409001073939542378485780788743215034864455088201159443848209098807658849730917868524194364901310630892981771694492020951861247907014050896075563956023174826281338143770025304540051359547322590732202774771177825301133312823096047515740089852589761554579547287613776770215665566371066400763977992580377506305395689607236945920 (by decide +kernel) (by decide +kernel)
theorem c99 : No 3 7 207518934681744 := fromTwo 43 114 240291201652358652400862420118542997105301561016518231388907122252364906503 (by decide +kernel)
theorem c100 : No 3 7 207250465671312 := fastEnergy 26843545600 1454661 0 2 107177574 0 2 (by decide +kernel)
theorem c101 : No 3 7 207654734054544 := fastEnergy 18798870528 2507061 0 2 107173478 0 2 (by decide +kernel)
theorem c102 : No 3 7 207517353428112 := fromTwo 43 18 165641925487060206282007224355582649954430661272489632043688531513606151 (by decide +kernel)
theorem c103 : No 3 7 138928785474192 := fromTwo 43 221 50673177268717235967741593507927793062081137014273950096082473000283957886984 (by decide +kernel)
theorem c104 : No 3 7 121336600478352 := fromTwo 43 13 205688081925144312229228643544786896590582206939661438849908736 (by decide +kernel)
theorem c105 : No 3 7 68576147686032 := fastEnergy 786448 34616646 0 2 107373669 0 2 (by decide +kernel)
theorem c108 : No 3 7 139066215645840 := fromTwo 43 64 7067388259113538102970906939152042344103886252258266620998424303172354048 (by decide +kernel)
theorem c109 : No 3 7 242420442874512 := fromTwo 43 52 904625698009188590023446188177492849777448909698114959113734063368760197120 (by decide +kernel)
theorem c110 : No 3 7 138791404847760 := fromTwo 43 19 13164036458572267359591831980135944656370027424039272618675699712 (by decide +kernel)
theorem c112 : No 3 7 68575098978960 := fromTwo 43 49 452537155339537081696415790486461962384774364664692031020386356166865715200 (by decide +kernel)
theorem c114 : No 3 7 138651848296080 := fastEnergy 2267776286736 5325606 0 2 105272933 0 2 (by decide +kernel)
theorem c115 : No 3 7 202852955996880 := fromSeven 29 113618698416803273769790421221015720557002394574718320804404448788460474373899659740770075302325937150512034230771225131487735964292952499828367145130757570199186938413100154620643522235589184994470076320961606934963739479364998341838795724266979328 53 1020 490834293188752497329813821914598357460232723550558379967009685299400141936759148683545630135937606466691088647246128605228576988164721659137110346844909665929547659072172014914619280658158428943178042720629391843829464754113150999071311002369919554504202355079073117672612588815834207819175908951862114776628692655261303191084189940702565143899927903433970326307936205175202491043022448714355797918532460519079891778905064834580588621910725328501951767279612070354079432153282928355359373665641902141408566165980311764790072848594711484001150828544 5977758465317169722038377226015758499371021122558877020642020412549174263951062976011564651739595688561025995587433117595995042987027449234347951819516653666797014693197600493970728340190200534292489861415684329965491675886234752091077179786913248904176048200926968406483735225600115432538336810508990181730093312175398665818934368720567615115272548161848843097980721071934995604461245948878426319233520488105564849662725118796042791111936394703118596982917408852510017841985849155723962197130629723516316837164194790533869819704262138864205511058815651079021973101104062394680112019832267442779589837765620618622273750263188260950144291982275780786044455208125899925521723396289245608425787100185577850578942151600169193544754910869524929365215841054505926759920687670050231317418406407152854803325725034834433035342797664889197721320819965372604713382155537825916523775219254135920260190016645118293329849051174948316824333932854628442699237635237571840120754219291084283188192866064640847541344859777607169896606244393986704737071589936096731197593691043757513928787801655971332600985790059715390731469828969512261360745728904176445823764445448288474492735976901349586938492912527370873781215387646711662097185996298384203700411982462672708120270212571143146078511894071528869901390423682326199135538435268664679921579479509056552089639342563322967040206793821024034754990086476370202317750755506429776937876826811300658839507958554814456606544264345853599778326538953283369600676451280831395315654755580457450913823535395309890016738264122995642888953185593823160547760955318713090408493592924677263406323768503179187887502134878210588492097614297886626772840227291460536382781787064654574258040439494509701193912838503702892987817918185647237967972910683789643396545302177238344553366354511030137546215377648652500253881407807347868272521166534535041857893917947633984200162354671600024375664160510913670622288007288671565213142884322393428101534540404781613653928649193886666507288747476509270719483690172402619401227827871402136039103407053374625166236803226448703487569040462006922888534768557903494930872706515442313153388378150967164635833003168580545378808898997407977735441029745508090219897948965668956839532653337489904760738287020184156208476127171955016075264 (by decide +kernel) (by decide +kernel)
theorem c116 : No 3 7 134253801785040 := fastEnergy 2267776286800 5325606 0 2 105272932 0 2 (by decide +kernel)
theorem c118 : No 3 7 68808671382192 := fromTwo 43 71 21711016731996889485954392276655349768375162466782356899385422744935292993792 (by decide +kernel)
theorem c119 : No 3 7 68807090128560 := fastEnergy 2817532100624 23085861 0 2 104224357 0 2 (by decide +kernel)
theorem c120 : No 3 7 138789565546632 := fromTwo 43 146 8834236179554291454946623036549533072973134408878991182177431493189566464 (by decide +kernel)
theorem c121 : No 3 7 68437464369288 := fromTwo 43 123 3450873382348239826454921031870053701816949794489119808504278491856896 (by decide +kernel)
theorem c122 : No 3 7 103744277104776 := fromTwo 43 3 20224896514034943464126726222812395056746520344620186241448610103680 (by decide +kernel)
theorem c123 : No 3 7 207654467717256 := fromTwo 43 2 128580151947660777329898466780745125217156472538901128899723268 (by decide +kernel)
theorem c124 : No 3 7 68574836738184 := fromTwo 43 18 8227523473166651529741094305354384094086205237154012740431380480 (by decide +kernel)
theorem c125 : No 3 7 103606896478344 := fromTwo 43 11 14474011154664525633149906320602727740477292817917770200248112655585037516800 (by decide +kernel)
theorem c126 : No 3 7 207517087090824 := fromTwo 43 22 631873781396851797121023489014939678153441777304236968824860049414 (by decide +kernel)
theorem c127 : No 3 7 68437456111752 := fromTwo 43 3 12367949673485823696188482471945229189388948740860241461341274049144160263 (by decide +kernel)
theorem c128 : No 3 7 207516554544264 := fromTwo 43 25 686702796198131894387146529132525564313514253394391334912 (by decide +kernel)
theorem c129 : No 3 7 260551822295688 := fastEnergy 5291975393280 3364404 0 2 87376998 0 2 (by decide +kernel)
theorem c131 : No 3 7 121197380518536 := fastEnergy 114349209288712 86049846 0 2 57042533 0 2 (by decide +kernel)
theorem c132 : No 3 7 242824444920456 := fromTwo 43 1 904625697706463991395499581512898163738162861832094433439487110305820966912 (by decide +kernel)
theorem c133 : No 3 7 139195406893704 := fromTwo 43 1 1294077440023923566868260552583979839342205030238428840392647432470528 (by decide +kernel)
theorem c135 : No 3 7 138926937883272 := fastEnergy 2542620639240 5379126 0 2 104228453 0 2 (by decide +kernel)
theorem c136 : No 3 7 121334752887432 := fromTwo 43 39 344535177640012467055349042855643956924499071068070395530384752531459801280 (by decide +kernel)
theorem c138 : No 3 7 139331771843208 := fromTwo 43 15 36185027886661336781659278675982715003782799138131412732236756442159100461056 (by decide +kernel)
theorem c139 : No 3 7 138790605963912 := fromTwo 43 3 20746521458705909450951089390175217753704350239544468816025989677056 (by decide +kernel)
theorem c141 : No 3 7 139063302832776 := fromTwo 43 5 526561458342785933499583349522925065200087192352461026873309134848 (by decide +kernel)
theorem c142 : No 3 7 68574300095112 := fromTwo 43 22 110428468110107363384912967568873336427784958978276676065009684599538119 (by decide +kernel)
theorem c143 : No 3 7 242961875092104 := fromTwo 43 326 1033605594397733168126346868357259940838005415608876999546630461700626718729 (by decide +kernel)
theorem c144 : No 3 7 139064368054920 := fromTwo 43 5 4936514260441905818968668301345706796065157703651900753535041536 (by decide +kernel)
theorem c145 : No 3 7 242959761162888 := fromSeven 24 4717453958927905194722596684233456310584233777606094657119310181106201976414365234883842966558067759570097715653815786146709976379498654490714253721240344325713037365248 61 631 157580861739310365209605466697782030626175892947576733532707161399439241974040565252977419319987513238022408310713952754742922259043076796115670754643183430022531082074813576837515322980148568781268255273491844895488686610584059728361534725396042727647360333942270153085519059827768546615151429900421764844342250088589019603404808121414785756604377801429407418239325780531308013534067199015448238659771842544571094100468869562478977356495275823704667031246233329981789560225613734746893993847388682986466962065670038920118112232374177545093898605261254393483632295721657442007301662837833728 52950083876248250610533101325228072916694269850806150124953483252998842449223769443702913241136293115230210180740715415971998044869695780192196881978986355637009967084889360356982284203304515190834165053194782871708021257943457952637981053691551163264156561981316219358223970383248338226510731035435941945601081266106175826229354720694969104759295404596128466379973043785397391888879427129889596062163346140594266123000886300971215798032093857014598244510536444792493506934099981384753349470545976597465119524888599887904611899643181658664295439521237979160031356908499213634243537542962225901942548639201887011769129489000367913382447286570499380599745121668387892159498078741901121850225276322108173525755425040870870706185948345971512913790470853420426733670540824587676596899731354840217000125422697526403350541595594694293930291659617557457798382236088919027277327271425471190974620041736700919196762317174211614654667324518825545340612824746881868205358110058979953279731803806132790295471244204520707936526110897695762790164150899224022086788786493206660509796256820937760237633445844095216046390214155272330390710563017306446474577443822887633846903246370153074460944278207067657519144119623258438220218383240178171424817307554904700397309531056022693829993618026485925413984611043068049857488932151412942428283750761720201924419546208089164785691208700722226630760458663476797658210143789441014756580671993611006406295000515124219813027794041997505097931324963005643529417114274781488597252916894283997179385563778662428465089490331690001383819264 (by decide +kernel) (by decide +kernel)
theorem c146 : No 3 7 242418595283592 := fastEnergy 171966464 2188341 0 2 107361894 0 2 (by decide +kernel)
theorem c148 : No 3 7 138789557256840 := fromTwo 43 20 154279194930639070334525612883874895208396862675274960021225472 (by decide +kernel)
theorem c149 : No 3 7 103605319385736 := fastEnergy 131080 17892678 34603008 3 107373925 0 2 (by decide +kernel)
theorem c150 : No 3 7 121197372261000 := fastEnergy 79164942057472 68182821 0 2 73807462 0 2 (by decide +kernel)
theorem c152 : No 3 7 68436919468680 := fastEnergy 105119744 34628661 0 2 107361638 0 2 (by decide +kernel)
theorem c153 : No 3 7 207757009765032 := fromTwo 43 2 128555043540748452076103585445657557267405650749042106738671622 (by decide +kernel)
theorem c154 : No 3 7 225334265135784 := fromTwo 43 11 20641209167037208598637939975323016407319415969412043277938794168320 (by decide +kernel)
theorem c155 : No 3 7 104250546602664 := fromTwo 43 110 20219960847771714129048173427008578427041399926632412567908290396162 (by decide +kernel)
theorem c156 : No 3 7 69081106236072 := fromTwo 43 13 128567597744230917450729910893989105634503864657098022406062087 (by decide +kernel)
theorem c157 : No 3 7 225333216428712 := fromTwo 43 3 103845937171301015480417241173065728 (by decide +kernel)
theorem c158 : No 3 7 104249497895592 := fastEnergy 79440251994112 0 34738208 3 72705382 0 2 (by decide +kernel)
theorem c159 : No 3 7 104113165976232 := fromSeven 29 449230853809107717471017250473613005695016420525776665054603705982296568017106368648503869908827890539932506840536806898408709434314817145149963476730810388343010026403235368949261626559082838121242424163410319686057796355730496901414120371760758784 53 932 31986021167323068700268423954061863248507923489574853705088929814960457813501581707831898001379804229001102403052914947119908930900235844857309168764336863146669267274452177992861229254172681760261888759089494150882884884934824435796832942677401717495327039224238983351655252855026514132108183443429490220836102591740591745501351834493456398957077500621644731438296413115479010412385730800551820432656498765957548328403920750040720489582997049417109242256970517607252574627700368521999325461234746660541245885259751625293524210748639651943618226237935144764761440256000 5977715700025036934629995648103063203289043523128965896347622548693719039728798313242399341180403930746118901447609340955412014385512431159349961969276731722733759763904690043303569870687064880699152316954339370934385185111108852433840904226962191979899418322671647241899806456859032401848678473693252507126783304286017715356564028100976226554988510065306125277246332925312558611087404780259069930513176915874719117070176689448598674417067982713227042026182404306286145249159286979924175860751887140311153934540856608842522008641922422116400348483828285412287230546280671498437289145576840699833209278284005403990972721182981975902085122637032167240127665817316960719974621673619930966113331720709957460529513172554825089370155079480926838332932543576112520326164542810084535579845927659705412610594790254835608078469294976152001277429437785641091982648915370504690479353734734915168635573827053647662849479102070071264065843992518934171565888446292573271817499930753342443109164640809971052442207704344471258710932109351484469309491310724227480278248186774719565357465395270543277756791165178725741260135158751269689929692970014953313618701922448140340567543694909071404185171841066191281798217444026804653206643480053962993202892940481675399700065515184543265642958029759417883916268924267872137877129767227513246994924889813068338306558286066743561119588706765242669784451994594787885038248771536145564236703946407662411605857293091308810967207755182367308470771078787283411175124286530724407323314889477139243154556029944074160255976693125607448490064782944410376964945356049045833279154610729743287427648799888956744578342655495590929319407310399463160437064111336124684382272286868145919985404395223462395483055785809595382880627451721928129100290058333424003817032464536831043200365543441344811250561753812834405871097755878624216080983622572046530201907724789744118958275470887211625366431833142726141305511451221915093851857632125708916195109447533197268743243520280606106602126039679019666538193270093413425399389403774931907510649119721090199850683010629300039160469566324533186646352586356190208331082344851830368794983971004184557950199096797336782207545221959198600241311264184165677614281499094192111138584360584738789852703736065336539829478637561296026863616 (by decide +kernel) (by decide +kernel)
theorem c160 : No 3 7 172572763636392 := fromTwo 43 3 138034926935811275748730193284836450719059067918078548123390366890065920 (by decide +kernel)
theorem c162 : No 3 7 68943725609640 := fastEnergy 105119776 33645621 0 2 107361637 0 2 (by decide +kernel)
theorem c163 : No 3 7 138720569381016 := fromSeven 29 113618698512851332548549937645741563237188829938208946160674078496536575849140550965560741558306754129170596611323946542130462784907428298066040453265465835275651121997170835646865012555627966285168517806723630285661089804825119205461683840500154368 53 94 30690384866874539334855842607597557736881769339887965277684385379766553294360298816942450026674470779682087619134143989024442470096043233912108762877006255177805217385185955092069507253262113198034826143958925768096014222829760757744526680910235863419339745064828553774870662402208084757475308993392432028322311464322342147373292134451093655540722754286385861000785479521954478773522529107034756415422097847499750679181075567777081543527664862723951433369440096206837490158096820303660871242153635975257166358760205640076770325460266765636772771602059799057407022322518 479078091610501651574554444771099421506090826692255898181036440582244611850965553233370839789800464526886264785417934965713371130012168308131357251562946474639694981757664551638331938722920088031054364723356039787482522135620768353131993522225386537522245130687857702655212750303177472557261331298597292178362032500512349984280705946616489039960156818653338963092685376703292601065283933278866099185657984589732840313392515693029820381959910147601335088402523899968041801668993811441614534306895414800313994984073072908803568905748257326616423094118753478944649143209455708465045803213052319748880184163722332610844014941053581712235141355425885338001534133031834688299924721259799995609220169740407541175703637721566636796476316214880022669910464577034014108610877603932212621101466903409410130921675508866272415279854871796942727990665907717313260887841591903634423702787394367647541587864480699615761277145961253157630230898860123691402307253044368905361481818874334734898231591249028763280975107860925446521938122496553890662390872770580461575377854279450480938593793055882047134520124413194338309647471097479136772719907016295730453074751137172525804144602692966310566281571228713394783083549209448870903915234746836984598116328076217860534555565367413776821674854882009350079307063959515984449471471962890092097579943360488270214736187585854897468876891876105052889846365852076590419798930001645211299097724375630309333274044870906521843306066941695535461383368384872778958737658847401767168541926448474278240802888353264904349537106140451782649218334310016768373107278395666701408847772344727524678968805487648617245764532577512121823682740361315152473889329073532831573985524298319116555649248700872868151776826337253819152143918690982737850421905096933030445152877920084528489797016586339334876396275642492376501390080901335849947429148545014833043082215020926389174667016220308207201885605416122004892481012305478309659331236482532761046236882214545605854499506492124331538642708983590638335475102862891272518692736674602715054748542579258258672508372747871411492877488274540378376817370635370673718761319497994825447321553124220026568824621894535250428984175023530072956252462973040225375464644315996593459613670479887101809971078436662720886681526683119001798656 (by decide +kernel) (by decide +kernel)
theorem c165 : No 3 7 190062551122584 := fromTwo 43 127 348449143732119113341717867518638449230272 (by decide +kernel)
theorem c166 : No 3 7 104010892329624 := fromSeven 35 552067497572403944250806042098678308046517438470580933065278046480585873567541591973949194543945174839239174691227037636449944427984043811039891711578423042304586013982407941178973113719527389009198609506748795631733852989171476143156183793308374715872398818957058125044707209449315050230425753322391976212413605098434952316280282204615273180362821093206335619072 53 81 586128312563333873953153458790075522019130466498622536720595479459445949302732674514332633707567759167314371668060687700628904076768270571745994816396444555596432042873879552793920308808459666486942927898230027499257554348426101533349118402464413506985340410592370987982267668698269534116516171230075153533391157711595984023419053794890214473093593594148802284321010405583828036165767639903106596252557058574847105586961332624895595241655319262746883913194712400250004912027238426582561761861749583107501171524217834645393448251078761947594819339572463271936 1368359664107360038668565391888995060329759732152999764845631781228385002045383057591487173012688123210822013625038533146539085770330486071157436414042333047818007198249757219430504254921307783767672435926138423341220253753712442886777494050841274963087968693260486591446190007640950724399059785500678105183851408429699094005399186762922324529774000552043801655765634522706185531656424027925368566028216847090332996209174207053919349002526325122334216977898367857232001137526394057208099995545261337101791236547535090979569842124802158443542679255362674805490425142062998866856753596673768421605807580056468379426235145059037049841739778424979307420140040292238950096313693156731028844217461273074243276589584785567459676791978105162054704385851588378135909976714140269000949587904217598646162709736497800786400283494916728711754031176844482282893561299142742063856004705636851061262362476935244068683211011502325940069800967438199212491799110402558269005269206411419172214191621305297102099870986987889239350570870601532188288802860207261676629889015254412431613566458785116791202768942890339399478269040114848719070225312387034246633329640584250652648805653963653496675164052024415064800353426668457869197781295143370342913361458334729213153508214105788818555663331055166921117218480770396153351589366952360031366035424767062407286195611559913144627964247691142479674154803294834537473594872392977983582939475802834329820549006274271621692194127907560509529548533987191080878561981840341249347396784504715623003005232042083683840381912153860331983461084470819520900859300504973631350070892548596580807202484097558282030137481686496071693989307185180115479612290603554638013307562550723410010700285304782855159018259877297397279790749447507684217451437838389345266778493386127768710423922084487035769487579659274438409520807093089915717831266027881706396958359583729932470146874359155802208365911716065428296527197440046181942807178187779885340703081309767233205711945058891139675696461356416681614213963941001680847950002981447346038467735110940590205167089491701274282084995135404233652459232435376463434164620540497097851019114465465440489101518597818341169791916117205580390580265209980667991406581598022101877693220004260972032576434640810032716920905541270648295598129207435803667829195925679031422739585629801671638281304784872269465762245214377941225625104090087519637019654678051927600046631555917489850123961064556001265930122020120051658542876237438531301804632143739378980823620711790482829596830442421062851981202512885240272996832407067836401874666613257431886375615677103089281589369132693173725681259610693026794950918595039276484375983699962893182367820954589587715897463374569976936832348424065252622145979469337882908538000987050769775340636887218848413620647299884057454323748288311614343492984544137380609969032002963920485438011250993494209626453851656505788020083821864704208325619286737644121840779529316455538879387870167664290667536636947996076202905026079802283968921642276349923210117052598655222380539275829549898012113703007830006261607292928297501878869510063821510613005379095145410448036924717039016588167036985768865692661795826502681754085138921816990720423132947559186062514832639359505008061246597321622331801271023753589973281107219102188942627302608463087169951513262186039296 (by decide +kernel) (by decide +kernel)
theorem c167 : No 3 7 172470489989784 := fastEnergy 87648370688 3559956 0 2 106120806 0 2 (by decide +kernel)
theorem c168 : No 3 7 103742423319192 := fastEnergy 97067871502856 35786786 16842768 2 54814293 0 2 (by decide +kernel)
theorem c169 : No 3 7 68841451963032 := fastEnergy 105381904 33645621 0 2 107361637 0 2 (by decide +kernel)
theorem c170 : No 3 7 138651850392216 := fromTwo 43 1 111742238948672614288946110781924614296865116647742969423492137078489088 (by decide +kernel)
theorem c171 : No 3 7 172065689059992 := fastEnergy 26445086720 1463076 0 2 107169382 0 2 (by decide +kernel)
theorem c174 : No 3 7 139066484097156 := fromTwo 43 9 10601082388670305977502404021100598843818184508030850071701133792299188224 (by decide +kernel)
theorem c175 : No 3 7 138789559369860 := fromTwo 43 47 119726214130147567061192979007768661757814311066009600 (by decide +kernel)
theorem c177 : No 3 7 139468097618052 := fromSeven 25 4514673010173676552797461146567878153216809928706624322957231093952328301091765707652818641504198049952474498909093705439810426139886857640263183661921947953598219691223409111527854080 53 139 377276002721361844722485719265872127155722616079256895751202557438818929176597498282721035161785926972120480668949913932286666666677481180185198081397473575680786422596816854674714018115624074930831409192313674098514209595862403504568760239913227999998889664485101708086074250414822948766487706557540026024901528233444969605096124615652608117919089649638282266973108387260580913985353734680355986105468364784503576291002465142709587291779908328855567990019598911571821750654036581846451702710356523210007210345864381521524463298306024125885535306319 3751661817821666719650897649720978552315624354576892398285243425260717649468875623302256864826232673344632055666045638093803038240908273136584618513620203076299791707021554909027863998157348995821678629119088387480412029325603297594122384267953862627387639488318360968833638003219852632026086426035992546668071250843455444767941407988000326569675782822589231278929317397237384516917288918837374742780749233334307809272839017237078839917088527949200572244070384818040553864303363502088825238779458180763592972239786742552311498133702974892558047241440786383395099174289279160743818752577161344845666163947260950669623497537880328831825911767761451628567865636189244648920078345590733310800703408439995372104738930782873856674621983958833432765509571414624637711446439007556370211525913203152356089756040941022430786756453931540655655990691912283817271283859670995720308324693619818344601545903583021334227263232477517023467654456679868107179105369957263531479712394985041918555107325713504600223874087375001357509449347484293471474829220321948980040482974450531959616600732973102856424600528904344613561910854537496183505957044658746808327938375085756424611370877248068866969437957377529289058138375280033804066591775806099825029223353989941791641860940961713634901301580561064459753714377039094932062247899433373036109191239089894860400897135521181180190087022424556773825754771440342717310386205557222006971608878012124699655184464586265159566054320647240955671636251651911095292126175396864385665916916155332699485729569898632618455774240569193432179273057220435914353609610086008094074325792548533298542100587850013042450338316544295155497650830180177709229038982592454178255243911890944 (by decide +kernel) (by decide +kernel)
theorem c178 : No 3 7 207791363358852 := fastEnergy 62637803044868 73535574 0 2 51799653 0 2 (by decide +kernel)
theorem c183 : No 3 7 139399378145412 := fromTwo 43 35 2274096547687480434867045244133217468473237686976517 (by decide +kernel)
theorem c184 : No 3 7 207722643886212 := fastEnergy 8848444260352 20337683 0 2 89343334 0 2 (by decide +kernel)
theorem c186 : No 3 7 138994577215620 := fastEnergy 13203541098496 51794947 0 2 73614694 0 2 (by decide +kernel)
theorem c187 : No 3 7 138928517056644 := fromTwo 43 1 9290754216588692721571926770821488513040973114155991040 (by decide +kernel)
theorem c188 : No 3 7 224827989461124 := fromTwo 43 2 791547485020716179653317280332827495090712785807704933702470348526969708544 (by decide +kernel)
theorem c189 : No 3 7 103744270928004 := fastEnergy 17603997204484 51716166 0 2 90400357 0 2 (by decide +kernel)
theorem c190 : No 3 7 139194863880324 := fromTwo 43 7 10601082388670305977499785004457511094964903935850851348580000362563371013 (by decide +kernel)
theorem c191 : No 3 7 207654461540484 := fastEnergy 22334102568960 0 18882848 3 71652966 0 2 (by decide +kernel)
theorem c192 : No 3 7 138926394869892 := fromTwo 43 2 7067388265746977565034301860408893580494254810714129790821793633589526528 (by decide +kernel)
theorem c196 : No 3 7 139195404813444 := fromTwo 43 7 47179906668200177642975194611169175514503876854770421939256181129216 (by decide +kernel)
theorem c197 : No 3 7 138926935803012 := fastEnergy 9127362560 17053221 0 2 107242598 0 2 (by decide +kernel)
theorem c198 : No 3 7 139193282626692 := fromTwo 43 2 138034926935811275748695117245540509049022179443441304177491024256434176 (by decide +kernel)
theorem c199 : No 3 7 207516548367492 := fromTwo 43 1 28948022309329048855892746252179113202291449516196840134906705388807848476672 (by decide +kernel)
theorem c201 : No 3 7 138788481696900 := fromTwo 43 1 6582018229284824175756115619114431706271666088997343831749820416 (by decide +kernel)
theorem c203 : No 3 7 138927980413572 := fromTwo 43 750 57896048096497799793232140119423466148077496922272913591443756077264708567040 (by decide +kernel)
theorem c204 : No 3 7 121335795417732 := fastEnergy 1835008 13893 34603008 3 107373414 0 2 (by decide +kernel)
theorem c206 : No 3 7 139195400716932 := fromSeven 21 5718631450705441609688003996642135579419916699113914173324231383584330828450334567996796116608271865128413959337009604675091042304 43 430 421292958185522095594686350182443863350768354805903629077643303773794338720971818385576130546497276336332100476198870705941976604216175923628747929225237200708485853759207603613012819328613216597610691031939748223544439459416868007357386947716460004012084508006920039423711956894871835543978314650357483909707761026325673459892112557912626184203424745383580983150308311650209347976073487763780731713726971904 97780487539469729204327850879722145571688362781566553903155431329464255003937092457578100250178583497632364651317014842606208394001463218633778943601787503068904038723109403727966120516606165949412896872956780538937064370606436527544933919642433131355735992311617150714536304214525197196040993500993534664210832750794216694387023348760310321316486543193047202632009339528363800524697767763811927064694357311342400823926623503025917235307987165379522416723546543088780157771990496625762924387633951733424802704470878155416976446277958228036581900202890664084121042951413110996153519142071528279606078849329828100468045921081344091502989683193991555181909823037087064735417297135325493084043074188370192475368531548812727154116841220126439249446333289575974992322198408067597182505509061262608411257074184086228534987106990837260579156037021303539721318961245723931207778954404799620263779995290096614397062698281120452023196067472926619954070160593621949601266918195151256099771756549334588636859949755501852242065296523515297335868331535622454545518209710808801614097313523535303744294750053022878810032195438611781627180268017182832166867187368759768273229051832094131784407319505777199104 (by decide +kernel) (by decide +kernel)
theorem c208 : No 3 7 121334746710660 := fromSeven 25 2390121478165408250452140400321422051265930953957265809171916908501629798420228509323951508816985785917909074404721696783525485104432675266823439183423245112764062799708646674756804608 61 152 16104075468960365616737422033403630714723339041305098970894240582057838478227798772399538586574745006764479842494575285583509106035553858453749205880234336689273879408891357040874559735001055258523270470500282705075304361022437849790606424104646234068734538685004542955419088998077042700994418494451858714367379747987689012676782071527296380953374379609960862231718807809598947712967385397099809939164630002029955862351034275118402725251593899226744496460492617003368991910218810820341030276474733938977502447000247266986343557592226372045012743788988722353282151632022248080563902135095955443540739833968547474391880624348998098674597772900012694 300693247018828100734072822398961412823568769976463987635834858612811166827743014268743935716994131679633970448209099212399829866634917327908986483948339273378814858506572897475086459560588572457150524859827874767467719011741210608993325455634682076960755137252600713056904639864993640635638772496757152371490772867733370750924306394435252683567534876056713586829551330262826431710673540780354431123655560636978670698350419153163032458875179824687112573124928780314009552413880217483140627584984906632316125687203379613945472527650407283902557112896250467652186491957189881890318439278213865482189572059067716000868342198017207242921890089865441619822114341475416286273755340735359783729152851094418479501922930182641538239313532587245434832180562675077883619311153497740863517842605485681740671580792974446248039864174331028254007170119483994840595875399147987263044104822182686219191735949056916437555014275812411219975129271911432181374425449485659590069023218060614721130945707752538321010007841079540102122308316786740484828566084952084614592795042372747822202310106370201139038220996876921695633140335373189540740402796428402859998018067570263367349985740999560208123209213143826042167999060087738913951045526226214628768552864521825222879132625562909106285002449712096632626037301163785810786744527544757936394467330418731102582867538455164173958121424183477541545210374503208817796143334695861212567030464613841412297140707758867834320328611560793647160146401826569870007073426800234166512939520401702884203511930330239171703776751843776104333487720464623113104192387286073020750379979679842036656880980786292264688670273926684449609620770753152927073496906400106989935060984006656 (by decide +kernel) (by decide +kernel)
theorem c210 : No 3 7 138925858226820 := fromSeven 23 442457688859805562577462094610201902241434331175967276443011487498108756403203058339758109404216782901163528143330338288359695245319208577338875391116316672 53 58 305184227147413820542614441117278057026504962021488691257769130429509900252049103431301417941868326528063068705976477826291172627604463490967738786759544191331868754158499217050873095335375855416104407566047376963732333178735817957352053700428012835643867778199995628593022839553618724145693904689373963035529758721023769638785191083002238630788553817569094409942299062080265580619638129843913129082272258876239128479300439635082222926890469161134842203021768939865896397542417607317630212921243755191327294917239929400855797910654375233264183612612403040913 30500533098010831527262872493045816840746287745112551989069806172593188245220122843632001398833328011953866468790363104283608508256008793996443036873967333632477218959823708685206292750178069720316587573060421197718856337819982607440501498075605118654910462090602195450893004508125107506740137634596514553746420777337322743781943416459743103003762703845701463729501337485869241968392144079540213130685662955645216968221426756495291080041711572149492321504620727320789647199083226263492340629609427177551644986726941152096043600330330271391685752902215865867317104319970087851070508829213525078078017290310478935102114273227661241530893560854289342903866281695768718927742899236886494725808939747187633493321828066413913196377335134000827702271699099280530344457413417999669518552351889452936200852340169284166667376334623126000743993132653045293791619635691533473671418239294765735152724393117721892502404031567596006477212983232318807493452036775550925235831161741844811664702011908820184933704933774802093457628698421477523907794007235684440102185566326381856329893772502795282656326474749403189606544978069559606786560173200897168513830599279010528903346876314431323392120226647211397237912693369666341374328442030248912016879020502951990608291763987204668045875049562185842022192656045770724914713705582351492099741413735162933516860979978478276310002519697853647195423493684001084369755271896026619231911565739002315204986880 (by decide +kernel) (by decide +kernel)
theorem c211 : No 3 7 68574293918340 := fromSeven 27 44437628186576879000616399792207013112282528942839440668558927574908284402216462082330223086337253910406156118107123739512100280550808074805724287050071726738060710345025763421297852162467901572883098772637833240576 53 1061 27883510287855967515076240934816204504190354163458965561672583674734283538697150318489188810903586338519308532603001170688258410093868721906652106316993738849483483652736255173091847615174164556273971670407680840249085497878819673174606507356543118610432147199960447117219115746335948318930539981963986455104549948382828204081288743679587457487077341734893367504973002376908098963413002834264269026732536278937510804981123025507021727052872726760437123403287042340468195279825180976639630862856882195938524217539230813931311211170797510780226303919496740061606223905299 2186532339346929659735992668408292060193153523672782618795117783115285395458985736825477401954071224934837008264156633608392461210935458037068296281793628326878604094297083975516198340506064634618091044884948100746583268307398090316676676150122070921347738535319264886096672937918341848288241779743800927475313472256971762414599227535928023282591916203988804444011296983704348642951772919826095810729701754632994735660652379248907161467832741379946686972627915103851620162642359947778368049976219556050297057704969175138633289542945789303524034472364189055987803692284931006784901470125210337539217119014756925690558771079981986579477541007702704599466781320808083655983528372970315033441801909643380474208563102673527635098135665128273150349351562096588117261499858221622885746481738767704312425790500070997832456914416793345847084243332455244801784113531940499258630669947192153317819719939905966056399698130895121743192022293037303168406766315548429220374310282181815657436594082083071919553615468110423037964594697786186586853660156004686216249090625578238417889676907727883837601894346271286875465927812157817635206334912311564415868503281795997649889205432709138165353946854829340252104116346816500913312021522405595727778900150881872393131189888677187145919105801728295109425949378222387047668424420754591777103581444752669049452623816429487388551594284777560177933491986887878456887459265555807710579566750483560459856685286819793684293352017501318299918306529946379760294379883680661348389365984289387370429687141753893237733952702347732448205613976639245750866505011187740812074796810615457253707607293056000018235050452873978721634870192296007440385951726530369820560095884603993492861099712564480764614889606096197822651575557695440857429842075184016600879053009392345293685858506900840604336520578801277291841243929511362037261645953233704823841455199117494665621756789100490562921642085939949892978668073164855195363659218644043412851027037766141721418139648 (by decide +kernel) (by decide +kernel)
theorem c212 : No 3 7 138651043235460 := fromTwo 43 24 3019514026720871657002705689746198635447360176533838872379707713679366 (by decide +kernel)
theorem c213 : No 3 7 256085050167492 := fromSeven 33 1630682216604477191412955202728904303786213067403201985588566938695007898435340747973428847061892582210341454896918336564696797587342879646673073360530769472289864597904358662638962627946374039789185502168541433973856107910607587391054268237045485173119697275707617903518585960023749893195736897223444823953816942274609152 53 122 41814637165824457355512067839699636197229164790566601812774509697146167901776696540418458792949979535462278006181934909549705912005843773403393208911237804533092995869415262494139051299505804123566753854017168611005655892089915994892964775305906613953460065930597008080884792355174523087567893999044958551633692008707861521328538442078158249063265502796170850617473663784582258017780622733948167045607086387755662744811565583065624551391004987766702448874646286238223994488123216651346947221800014865120955036996539723006575741449736233648148140789574062808096314012439 4736805704050944411897747523337207714530928096861080211920420412185348485109272433572442030866721737117010789204185998149890886182407992802041351365289890829242875634340991961089883945578376004791196870991092812160044523035612506870312836253179274045606668012209441735454399562392442276844684145855338082391644362436270264241419344138135888945512793275902273202723997863979978619446494064532243650727993845765496861119874390292559048502659937513193001860675567183939819526731851531045109933401080650997733212504865190870997645117867031127326056451416107483785661170641914727509140621202999099282206162423894528572115219714585282184197774981950543270258374170917637910409111779546852963125507476597574734175997158562752854854916611592344711211196923864634429177898778958920884700001066186686545125045260868529868396525293348010909440564318812556995234591325132657437989308079311664382535402634247320294521259943832238493234865446433575659190376744703216206589388966018117355798488876152249499267271499150158176653094885375438751389105539754617084171600706349069171216461781621369832652976834668212221645879077052682166859497816553830672890917615983243772500770227735433757181587117369791464332334053504021325938053926243982673687011653628163626232936044810307110695369309817400605823600530404390316387864185069290298605680756573270470267554945237773355994158562120407679806848841147619280307547799308619717325098303449944102059334698616372087088163985747074081152723724076984829922842696197085241589419629376353051001931727027304777580995092494696356243194724889434642385449156310728293339795725710137847793741685388712656671770312927497048030501993270785251698456285289283667630078030781892359157058398283833137405413545414138046418506725192983396260132401488796608038196654970809617515952431638051337307892082579292971632628527924732281606838648497735472118136506550498220591549422779411168178281651113615333253656579432831186333262638243188976401313201181450203414425435636192560904583767647451410851178954658228735245132147937974072439192656618780655415973953980731039812526255152579674365025977775425982927658073358051041290959150006006881172243634047378948355339971848004699932451591833617275253803557903981859235739072125905224685803511430191654687065009127631917829681680526112343735151998766111523244341152163624339462498932034089549236835343866876116651204871081818943673560134447652345481762788707732913375378753392771978680747648938549434245569808502556745301474442939111909802338902844209546973853397425158615970386078180051934317720598241800443599272377339688994976325956952377323212549504015315623124870384096604907889665981148545326583727706958299339399397990876052197609124239614528493365857029853635791808396684002348045044589167681047972625335637140958927301649431566784666580513993410181414038845489796563129867387933753546190877982731241980966630392807923956940590747359487954158146584288466195516704464599725478302274141816832 (by decide +kernel) (by decide +kernel)
theorem c214 : No 3 7 135001331634372 := fromTwo 43 69 51422028143797853643671726652218035159701068965667766852927488 (by decide +kernel)
theorem c215 : No 3 7 203324597375172 := fastEnergy 17179873348 1323606 0 2 107308628 0 2 (by decide +kernel)
theorem c216 : No 3 7 134596530704580 := fastEnergy 2611340116036 5448006 0 2 104228452 0 2 (by decide +kernel)
theorem c217 : No 3 7 134252996724420 := fromTwo 43 16 526561459029343965027542487377524901995456991580063567183301574656 (by decide +kernel)
theorem c220 : No 3 7 138960217477284 := fastEnergy 2611340115972 6496581 0 2 104228453 0 2 (by decide +kernel)
theorem c221 : No 3 7 139297410024612 := fastEnergy 75497508 16994886 0 2 107365988 0 2 (by decide +kernel)
theorem c222 : No 3 7 104250544522404 := fromSeven 26 19435267187603509995693439769089470092026020176117688140523374655737580981197895769644113096478624193673924750847822652201778357192415001690307856284598694273363613357519108098415060602417806405820416 61 87 14823871848072099268523142480383101459042479907556553339017899033426277964880443281432163396887102051233194680687337673565336403161233269087658773224640095975504900187400546478225589253986677557316529878335566343674820634158692338996668246132798165807824488017598976751616239798904498202317020126303975315354988135032988067090849831424571920739888479331741193643918197361875959894962665924249743744556032738035981764629870975535050940516608173961574248266908170615760837495158238222195270999092595133761385018996831512814249232665005938478574425865219710991342321777382112835458685956224371375677492328143264784377374996133967679769395099848409088 5594628389414435717290882267374065442634397258955224679310752046113421291929843349788246145333505745539368967935103968601903183029120975089782566877623854481284929083460224443986750191800743558819350401060613083465035482100790073499880330648598270348757277905112107639148887150023966915676809492304267868467627537439244585814551060156333306943849985369028475696114291525523040581797383369310562852008885778968735102782529843603682513990251968320401162605362516753104707531165815573298328866284972809551229055345961266571048879757827589932177649379595721837424099280090807713858170570713581288547371407188753508530882513385293154477183353109943932740247288818555012155064909574074880876449005376774507793053156590571161043260301439527148491487174179296984539206654849001114494172007761974509984044355769879242212698817677217803657767298025828166037047298353807169544654915855841277247611210512923297980945744330329562762846659694191847606376319327850573338436197489749294623017091589898402453164179610373475328792151815812920900817338789810288990792347284115819481315919713598876078677782583795638676619598752320543102005832926599684693588084222855007371467643908367214185894535501399754336066744366533293242487200510185070317142384431106145262030436040098670767388659860578851716826068456137301978761265974225325024389783727396330289714622051555051831486289401131900782345698846610868043913714689506864757523983197973872713242612231249349734262471189426413491818952375039094143386495303513564117594725960358329615000666814944969061309747895521990446391980840245316540046260038630583505548369918782732263460154398046156180671519687139498758693988350445655638343181801598798497053901351938650228537004691509406211670030827062142233243750083162917021862911348074702388059218476510378546435324285226642167938397312936348423455508480 (by decide +kernel) (by decide +kernel)
theorem c224 : No 3 7 104113163895972 := fastEnergy 201326628 16994886 0 2 107365988 0 2 (by decide +kernel)
theorem c225 : No 3 7 172572761556132 := fromTwo 43 1 421249166674228746798808376423459368771133125742725765282052177920 (by decide +kernel)
theorem c226 : No 3 7 103844694885540 := fromTwo 43 15 105312292060971826130889693477054667958629169174875685947262894082 (by decide +kernel)
theorem c227 : No 3 7 121841552851620 := fastEnergy 1703968 16983621 0 2 107373413 0 2 (by decide +kernel)
theorem c228 : No 3 7 190164818592420 := fromSeven 31 37756288693171144610871875519271578201447574174794835743052795586754763942618711610119652802574873005764169036280039526509261099637273053332152415132831231436760741186077293661784523133482777628316924002875090210632260987225088069674602172882993604828740122744412052192110744277450752 53 306 131183548590660550314755558981365353976251392672626220720906028522855246492543451782054333920992773931140267561970073647491737375505377171457991556413912617970361074837497202727467817093522754709504215437760434985329632919401490038890852316388468930124490181825617489765178704409239346081554362630644089508410341056477917070076370626304603011870201596509827620754054940789037756740296233268108268626264571992117624960794864249765743886672175236702741506316998286317850378092755878895415388257555003845962390786908073190536142619970817516939339188943028542598663946815791698 77433798879155333689027251001333943134061009455631498211111131180906316269385475459633399007639525422662632420877024757205555582580239248213225043305514377477359724604749264322350634477408950591073757400809548630583326834098893510214889714108875264018481280717498425710181283970885956727450065126635504769366091961851418599009495666150290188799642108722537285738218149883596105608542426116378036978519906617397441635167630069939945833313827105143200172117914827002402185898806539946207320711886351526216607541104986809052045135401019999274772215037066241304531622369224002003921375963902731017787070005653146690756082046826412436696693699527853490676952445038206386513811765465206023796920769877565791909596137535969568343451075182841272370990807321683575846029108864145146809544992337816082069121767731949373018061588883298155806507750407474479926940886598811055494350877833723984420666271663579895145803832189392967009684476453019375613137912747330788586399309024146610507191447738049866631597118928180109513826322822109825773185744846705103199364583042213954729866143641041702423625149908632133659174998431135510155266135571706629573398797112753321704418466986424401260922043531332765096447668368674164226871104759405272250281820205983843887662425804698106626491376202600664265069334086468523869129654094354493575636052242995972828077701880850442344419430191420233544690682356041724848130850430631113979742853787266489739720207863278813294541916485538185511176396072432607166701032872228635109825137538583289593023490378552305175807020868730181725149279479161634447436387719312492806804848802018420765596254660311988589630708970076152637455225355994450400184034166790748666415969890299492917992664592794030249176557975369492944549554157402052890353991580800728258140313612524447257437166218150143330697873300494077992376606518079518127179292425208807222296851428078924397414042387713390398975969268539029780004007035389543524224794016530961412847392522522176619922616664598659603492854222448335211896916379915425582572686381160142263100260069118519487442646349340310550834804459438400543467349398621743320702120969858176504398574492025834675086131275277994753591296235522577125868447571556916741636700289161068118893563610485586337877900563659038874975028667509666292422339159523697884360535206904229292486118991028963716068127537161892417107884752076285691985565923099090167065039875308684411748434500812771971350565495736618132717459277819767557068729309552773108222131712999080914198291695180855398585279854778438865354152575516412380719871407833460324648509458884901322721586794060567005890560 (by decide +kernel) (by decide +kernel)
theorem c233 : No 3 7 225298856710284 := fromTwo 43 19 7205423186049348594081885120218957328501143359572925498637708804382261248 (by decide +kernel)
theorem c236 : No 3 7 172538403917964 := fastEnergy 18554258718732 55709766 0 2 87451236 0 2 (by decide +kernel)
theorem c239 : No 3 7 138719764320396 := fastEnergy 2371090382976 6566481 0 2 104162902 0 2 (by decide +kernel)
theorem c240 : No 3 7 225231186428556 := fromTwo 43 1 8227554172114707144178698269264643354745947518969346238679351296 (by decide +kernel)
theorem c241 : No 3 7 121333679391372 := fromTwo 43 1 8800979966794500396224086016 (by decide +kernel)
theorem c243 : No 3 7 225093805802124 := fastEnergy 206831616 1205556 0 2 107361382 0 2 (by decide +kernel)
theorem c247 : No 3 7 138651045331596 := fromTwo 43 66 47184843181185655094522219398882684828278256312981036693058033287168 (by decide +kernel)
theorem c248 : No 3 7 269350030336002 := fastEnergy 8192 1193061 0 2 107374166 0 2 (by decide +kernel)
theorem c251 : No 3 7 129993466372098 := fromTwo 43 103 906395995117648592816694983607706072134334543898339573118425757366936928256 (by decide +kernel)
theorem c254 : No 3 7 138996699418626 := fromSeven 28 218322859666761754237066937680516948006267483356888269219425428534244908552634746213614485801540748124873510875348173937729271080218899253115398018370308753025982125557252332017088284872527452754191366606570536769217274805821161472 61 104 3511754410203873831256169612330861425037420214437820338349188372791267735081663515736076780939938403538317003309656734377727692600613335539544199474976550351109767837065649071364075250463056210142041390039072938561087126423779382895660041227988612078343871850674218322787682202426663514786745776916151491621545390658565619193752505924202460856699324342349062819922266910462041805020866700877473788175827245298198313041041025093135375628210498055413051453598147424615939130521123688762807821667920673339880284554060357279574109778958769630519267585375897816393743795561359617203962871280347193255915682206418285587670374478575998861312 17865638220421319372333646743344404223588221082756396473785044404459983375891818456665589614339729181786743854386058026780475764935315040530626930082202812944506736802148824095285705563755031729708297662595676548841095533044090777373601196713983256636400812192745702677664609067320348842644666945011489406348148166855061516382098672173354569569481903917787039698230941686062666637368875453127572415794674036418763757656241828723313134098846844056815604717187729066239926282564912561916044179183978272443621663375499254287494308144119042541719684052290406809636556009298110206427136474399649860153228744430241829969373375669700449423765689573382279117505249933073758905416505442140728982392144728504022504426849644572741923939234220171960896732187793154524013905613729063843357139354011752219982056910739038738841427474905577162047261826226178672881690628951023647796134139154338445458849520703398676380197116583593984938094813958203230606949589798275362674260787709337983848317169383812681410131051962905123745617587547359081504062811231126502392108285232111367789047694453169419987382504942218532171827931846953862207684245867774750729259218099406724845996125784624468645366483993018646578392196643896426071783702558306248410571938876228227980260353121986117536508426345013885911165025415130269143652306668183987199723859640790288295860843400584194992469266403416023168905078696085501647964178668884632388475482324558507023786940498923705090417621111397988530815903390420822019107290284532022900747657798313314933769171077194261349512252445649573251202739375341463572166474983928548771198618512063160251458849872430653534111425661728737781230643459536717062289491882726967500193067698620532768136067694890405823228783534738963390919828455429653794430495452158766490601660125778951237914778072220543900583794236599486493555595085881810837109464340550325524933373399876487620770357660443294984090568810892238329680665988893289068884790526582140496811459995477801944850118017593096383334900508041945730817733372490154895180162692427489967751432197597493850304151802461532773417084391938009036809488463679178654157349324800 (by decide +kernel) (by decide +kernel)
theorem c256 : No 3 7 139264119721986 := fastEnergy 67112960 16925541 0 2 107370070 0 2 (by decide +kernel)
theorem c259 : No 3 7 139065955502082 := fromTwo 43 27 904846606982690660220681669470053193837854414162335585099377246685328605192 (by decide +kernel)
theorem c260 : No 3 7 138791136446466 := fromTwo 43 72 13164036458692368437652423420934575372584013465444834532495720960 (by decide +kernel)
theorem c263 : No 3 7 68644598241282 := fastEnergy 268288 34616421 0 2 107373894 0 2 (by decide +kernel)
theorem c264 : No 3 7 103812989900802 := fromTwo 43 502 220855883302986110863110441665465805410929464323499178559822705316593664 (by decide +kernel)
theorem c267 : No 3 7 242961881285634 := fromTwo 43 97 10604533275110581752795761904053246805324269817384039247722230247766097920 (by decide +kernel)
theorem c269 : No 3 7 139064374248450 := fromTwo 43 1 18831307854675041737450431532986066795841065497051552284672 (by decide +kernel)
theorem c270 : No 3 7 139195404829698 := fromTwo 43 37 14926324003984976857999597593161669066183674761939475651411396536638103355392 (by decide +kernel)
theorem c272 : No 3 7 138790603899906 := fromTwo 43 2 4597486622598711922507195766261362514258905975937302528 (by decide +kernel)
theorem c274 : No 3 7 138789555192834 := fromTwo 43 7 36185028318347913151183089532286042197638815455865959462026883558891669442944 (by decide +kernel)
theorem c275 : No 3 7 103605317321730 := fastEnergy 132096 17892453 34603008 3 107373910 0 2 (by decide +kernel)
theorem c279 : No 3 7 138791140510722 := fromTwo 43 1 1294077441247265692245106462048619739319185375417718415413371377549312 (by decide +kernel)
theorem c280 : No 3 7 172066500299778 := fromSeven 30 8564955743536398747352854075860246569262602985409118498648891573958094262249992146972801037669876746858727923400856188686901076999506371178651298255386730808820821890677043485573176541207916203276095615986311384459099466961128234223173008483288463986550657330987008 43 422 3760545744752830026152923216462829411458105083955488468247917804508484662267549920233976762865931847907962545959873118230358901000072920316844313062168508089374832131973990336681297942202292680123994801683857599339275771518686241438458080854309986026794486739159262339799514096570049674042095289933711951123287572812267945993034771343928128511199443620645218400580207956167229401233496285187220506149765640255048037021741598692292016734208 42020917494617233593183302076734570463478107822227264407790161078713381375102905688835402751782306690907485892199427183822400843049080956612115627717720849168398618446792331012531182661294451580381702502971323001023780505244454934222929199929137754432498584549836799476648355703931843662447977668066387663483970396934302473636012398442574395284634507892735930205544586664152693578657593154460520003134027578933196355466465021716991908110359288146679223521563186545149466268186553221940847730198887920908582129217071774600764946689538978777624089985012907340003512236865956422525051207574496698054536517986230239617591262305003563529590045372898845750650887957874070529540707063160517267318892747457534552191899638725233414038918021053776251341492646865460588279664013223477972921637507218968780238261435448189980256048518761123841019048255365912848448949013327131727027727007273625701572021323701726003285128486004305960759626819316355652391553200061861203669902092363230164046829734631430558753434778446998519532349713671326061365175167504595238522314341264283319406458978146700760520098008417374679172844076767478507566552731458779289799611626046562018445657153018154181819148629966772267340045483151514404824898319245085483862433922888036488547816743711112145972758146522496585172179301119289757058827409713223878697502890886330076511242943362934280883152451307896947088261039066292386314505073043264661949541503857113769312853144000236928181671976755283344458681102579062688047255674838190775676786244765444013549069178881632463336897400852238849191116976180285564989859054774936664114948661316701109477441982936786919938623603874586511682288896925330854521440723996275144083411955066297131511406758683246970040242787938394208014686627227264695686893875336213812763541248975295003696189110123864520533926324034648237562865755564223416903760461355212413948891913657539158631192303886175492746330103716771958373129453610784139342740232269945798036335850060092558459971503031530031137074814413457066514574610238928554105071772120312919989781243346077022064689755749444870967087086537539789579609133391917352204812634112795499916372091686326383508668694298371474182462427459277470390401186281920373398598342337265460736886377095954852827057401182744336043929830833786413875542490759341674251532672330466713692240228030647021944213376137214308504902214656053186788907548644619802550516839873219940539275113808399527841067952341859174400 (by decide +kernel) (by decide +kernel)
theorem c284 : No 3 7 139066492338690 := fastEnergy 0 13380 34603536 3 107374182 0 2 (by decide +kernel)
theorem c289 : No 3 7 139065418859010 := fromTwo 43 49 12367930190737576029478442472724557741353534766402095548712319018468376576 (by decide +kernel)
theorem c293 : No 3 7 139064370151938 := fastEnergy 136787192185344 104992869 0 2 20276822 0 2 (by decide +kernel)
theorem c295 : No 3 7 138790599803394 := fastEnergy 26433713865216 33903205 0 2 72566358 0 2 (by decide +kernel)
theorem c296 : No 3 7 172065959592450 := fromSeven 28 800517142878816639906706516727938151752727020235159086346022770270441080853741882306995623320192201771102871576304812485340449767870757306823308506580315755259553308414633620269252763158330971355862398346486629508321556947795984384 43 775 15991729311074851721735465753473933016258482383316756467269980024908668313523265644592301633435209422246577789215653150467969539724892938860996560182813757836829459510207220237921215387143971909853008980001452854087911639187085340499437580794726819448183633522198678633893447156488549294067836426403845777107803595343956982824007628255578976467995721723068652722458774745337541334942952499011984900879490958871682331160342983149990017224483921202452225507459072 223319696863513970546975899767954423825026416998438436934122113518887769499775961191295873472996661771217547997499810126181900579316752510744342879907743651357077057558859268186744252057290708720396822405141218524439177903685010742607983358779393788458043576869982833144238436150158902909153437091937797400036440805655845441098928962109004307261867008118778313444285790142693707407043036653064207654457162965930470539047080423239094528768027744719502314689610376297484607831981851373223000796516237642276335954831265766907314754000073696250273100549686098525138451685866930664176704637020039870577026926672786804871806191692846231175033909421762657225633716863930918159235374928134980689778327045268341433404580499228236454387694301092601508906777930120759974908051078803451997906884024731476369982098945229163751388299387586352152286809788502993441706935583002405508860110910908564692653230550314240521543060793997258487954547046969348823260599169656589784092833284310965911943735061437130021038216633207943393728210379958000802732413109367271898905870333879637169971190178722808861060472846192041980494678139467598380130579926427422097450495893220613316806205884422526209766718325981339745391007887108344888381466699249649583146673530083802603943912595211996750289339620616539449823990590476784584221347537810798324281958393806411757458228332162494784656430700922417102451591864739950065250895749811341484905118100036142349769628869018087354051421611537490964821417988776524576365051245605432878079644142524216804648977289429464921250609756367153070241774187162945643676518767067028516504118335582500436260508447050651466503215902144799082692241444948939196601159856319936661378857886988430691757353232756428206947239053404016611641249382247464781320619069145639387476556289398590906594286003327701919628635568137863934591008065401733079196873667500642401418679288427428518723344890239206726340572097260208253389583118608823059351997984179590264057795027835707711804530751161579344425301958511562788639425249337106715105178144198284356873816640073579048439632493908227565388879689087327316765411686083293917490640324608 (by decide +kernel) (by decide +kernel)
theorem c298 : No 3 7 129993466339842 := fromTwo 43 52 165641912322973530898434140694648610962672552504622830456347143541096448 (by decide +kernel)
theorem c305 : No 3 7 139399378129410 := fromSeven 29 29715659598029959735546691848344426903104038025373437757769183182498258967080925439328065785264771383799940753742124914606198101848274426113354733935668754200331930603517464567691859787850359945871535836572919111663454037042232816276142874641317888 53 303 33389289754189067040875490281057646401966595159297394434364400469290761488833359296978454827282226303710807118788835079591943151963862350943453576026163465676439583047790844478444432705504740789968771710536119803175313966057715520489083131389229979112706223174501094184621452051038343588143442498772465363365970538161653311907383991501144946890061657024714724195948979829327543390068055796429043228626815544623548830305978210211236588123684654912417222859191407625425120229732058976559308135016872744063058139338329660065564815107204682107689960130398153079926433100306 479078091734004049570225442288159189981763480700227410689018374069649636739002569781389502725311526536933564053645875462974025679950364902414985072409047556557622440403645136595167141247343524715666026856406936768115619552599263162883879205187050554975867820373520978828290502348111428155015488471780761277569873684045712078683879985521270256915445428735387388107490591944627963465550014743952874479900459244468134713177899971542719701691490272945594664514447603776850493917588151157192310557149213925684563023420146372370619351801714248754178117628469050018030223659827728741439826341405359925292244924962236169217275871887218986583862074200978056265874865699779973828079901776619858566168474738902541682466900082596849348322983007106874155622540628066425433908743410535080931978447791597031787013622895145538643237858621301957564193406152972772555637164296219665643752583239872961442891697253580321079581974101372705220614724638812446425729382364637053550671718400351803106374480388235591029929014591482686922020891679358849205133546980034585122929425238561513541965202590447794324433686336846810858280441555655404672551187987176619382762118138057643856151187602305504175977424775526631112310038565980987863892662361806889478369294858844971794843492106657325015208827940630834355604417477622946130567533350299192097444948588592314540504623729824871320163122228263174399089159118752244990146280710025662759620004518961289433260873676379900860943197827644882988085874035322315659384581343847634790926496246267513823364039155819889486958227961989290247300558860999681082282505325529247180016268638002494983255381939058932899953458033843824930993333157174396478381284634353355139573957850412527971012422597281074029207097174136677540342997054967154979055110506900257536446307031517176040928568876886323628538589810955137364337004193218116996802816824060280637092687471563134518744436982551922653941952742046846269417034886678542460841459025159472706378669994854300132630987423400729613773706641661471307744548004268121765890088652484579946934195880127837646742855931474766529546619026642147521394436867986462513091089145929558659270317641921131585021786567623373559181437777305620205259882277560364807427446430239753425036922746379266163106331492132863940353126064774062278656 (by decide +kernel) (by decide +kernel)
theorem c307 : No 3 7 138994577199618 := fastEnergy 8589939200 17052261 0 2 107308614 0 2 (by decide +kernel)
theorem c308 : No 3 7 130603285115394 := fromTwo 43 39 791547485020716179653317280332827495097358926175342685182480841565196537856 (by decide +kernel)
theorem c312 : No 3 7 138928517040642 := fromTwo 43 78 36197506244056308409193614853814124171381291527396351071692859242569138176000 (by decide +kernel)
theorem c313 : No 3 7 121336332044802 := fromSeven 33 6374485028667148349996682064996637779242278820488615268023833002175252061634642219033660925236400335625215142566810099475431635616776618589647876888029313530986173776068675537584526389303857687401944178066537077858090033534302891375509208956302232230940571886744997898901782225565548959366418717488342932204184059481456640 43 156 1173464683776763079775194995615264448161303446782030087236647224601221991438371747131458185339914458839614186008034074639166176524482089419993192840094763338267698569294495275161583023085896584423569275307153337405796418666347044006173698621992164292503215269480441315027943321396059787214099696375317501947583921531649890936612982651353361775874443160853493162607582299413371137121339641378445590139914354614022975236881024657547263403997940894040998198739329748 4745315819492709697798592936919008570217969878556765619798721264764361004792345908103857058793413489405950846027534994099815154826623131059860155443649996431101727690652522695817308171284661259737545516260319441604941907764140963316534927586334091212576266686075059188228154704277199331076563499612712893800198357006989210669332589351962242858123103306030862253249466529735488802276773067874313108372241869578509091887301629730317318246608344152458361772853157346613880096950514047041437312811604575827427160554602210457209017547292270126031540543726881229884767854795605909054698090412967483677442765898569465664913303340775924282597006431217407535014868411643987135804323403175779559939976813908243714495708528631271923360275280536092557233827305992150991250887581329442188576548994845607432619324969582055781242965925492792517042796058074888836067471608890749421774819495482765269216015718138103694575930261954863357663857830515372226406346014316242170514946443871505850715608400464346732356528450191298647700871189022212188005577469576224992641171710448407769707801334298440420672594432605341473241975456565147238670800223846465660676772924584930710521374272989905104242428230755037720952266905532427860303167292981906989290065700801930564926971631199175915382380537321243445142732470177697344766796790958824078312725332182111760282799652696428765905190568036515801202451069633018044331010593462885117678417998450561584495888366330028152229144681234556312141090291179856744833677904846540884259118444033114214894236173617543045634411278854176308829519661242634206474245631543348407495311252086489645598624084250780865510970801034981931115548969868453146828929927794717001125156986669991908949983421936347269618123047430796974698923925984480315425936820898613066239513702992447590799809021483062067072836274860282274077675434338907447969598749551955979166291705832634446406887378630845246485038886089766196081948855717782148009283945409280184989055116256912621988454907398407441227972362595344076012287019692867817129015767376853605949864391579300165182270697336801416932302395329432839768604929229422052627828742124667542429639053451906009114783156514293547430932194478815042895188162249413181087268364561481295695195563166949507406258067049799799290143587932994253107893804958527241519565094924341708226087701875137719891596634490474607719736448658810811574782040157381697490297144292931998059646077622501941860831539335444196400553456734657448473332975453687181769304597063043946391963862977924648226393907614458025572359648258888608861650643780351990303077011690275035356028183838835465519312759334979935742037870224883789468241829680104852749550735174748340266387617434600438208818463368178459389179004934290414426276208207028318005194697383582763115758931718724771001155777796948190578690188100197724645068910059232567933203254780405047109950808228314838313156077267777786679865868682121139542917151203500505485014790542522849751324428288 (by decide +kernel) (by decide +kernel)
theorem c314 : No 3 7 68575879252482 := fromSeven 26 5083069914896188316366015944388755105998498110817360464576920108622741286467315354305528231165707517504393553710612342849344410618700018942043215590017969059161503554092671860718339991501596906233856 61 276 1151349482489136916663668273937177592465080735287043704086608622267682200444299995656675401101692291852551303067683427472663441848908483291974100430964335285698602153336820032542275734408380035584835153143482638816314044865021986341335361979083114804803005602642325616361502614411321503262843334002041593667512832186722362912816246006270213431988562681007863439340474065969268132542912919622471690680253115353475389104603383456650417971641124284651157712933024002973455971295534222678388006790444813723075335243695915253464436317974148204179873938926154398409665276045741324284667585909525565900625749042128116489162317085965550934160816221184443832827117568 9158176438054000055649083192287520816716231217108985256540457372942744146372376713757453882865245027269943283839794256690086804208835130662232357381275409841929087917718362669269554594243877785871685458696930936035944317566101852180081790608327700349599679618036425955737969156894124308010377389782152533979774099529193742939347681929092323209445398611817441088759172997225450172727602887659087790455609699425075834257806850943092347611711607616166550253816104700078867874403441040048268060628667704957877902640273182414012175297034489049257583931544104256767611696008255929802510041597016029239385582840513396647819296348734240814481043291526026445907312945888542158297006043597621480902591659580916536468060827964980020699641539706179085447573746517202365247512597320092196841736399773442452605126098911611831364210263533876879112665415461731832759850827613905271810396459405224698567884424977318492765017984837105209814797707679582728125761008841587521328086064424942274022004408046202763504066708864621853608697713520554715770481711399763348138000819053706919053102127228629800912152590874122604564537824971585163463340217565488884658721033733608860531814764311649961891859688186678243742076920313027946702444056800005773845179908689862751529226721745306129540071425824600979387230879635843298666443534977775294147654525011075984313372456197730147174526262311192217047221351687252417416969567025829955851998220910417661247651681521967482077513843722465933610049197079318641319435825653869580122955203370304589371090353391012982437389564292421050669467109983285123370107092723434829241712557527133375769590261418225333587573416115323445808422148886909134662268560472336414184622051253233791326608405298190297864179002016641293552805037074653739270405743164793065010921544538829090823756501307261652045450740035629783832332288 (by decide +kernel) (by decide +kernel)
theorem c319 : No 3 7 138791136414210 := fastEnergy 127680787778048 87040357 0 2 39216710 0 2 (by decide +kernel)
theorem c322 : No 3 7 68437458176514 := fromTwo 43 1 43939712147706765346850567500831009675878996923083260952583 (by decide +kernel)
theorem c323 : No 3 7 224827989445122 := fromTwo 43 2 6277101735386681460904219368965528256358035156234452074496 (by decide +kernel)
theorem c324 : No 3 7 121198951418370 := fromTwo 43 1 452314574019853086014414690336108886388670085411196837361734239352717836288 (by decide +kernel)
theorem c327 : No 3 7 68574830545410 := fromTwo 43 3 12367929453448690307085327371737692400944761701235582291816959397142200320 (by decide +kernel)
theorem c328 : No 3 7 68438498626050 := fromTwo 43 6 14474014605537701088105807002383342357708327006007340137664626022175312183296 (by decide +kernel)
theorem c333 : No 3 7 121334750791170 := fromTwo 43 3 14926324003247790816322762277357907399427300655414126714184181668228586536960 (by decide +kernel)
theorem c335 : No 3 7 138790603867650 := fastEnergy 61652913356802 69604358 0 2 55731813 0 2 (by decide +kernel)
theorem c336 : No 3 7 68574297998850 := fromSeven 28 3129294285667565484552592535268602547557132562077763543517839047377352013395332497143674454486850585413761780729470195620178120148592552460552692836269269944829816260239533468342485584990357301004868899198113324191571136101375557632 53 278 33669258251459115630274104234404452918625496693282171948794363855782684386762916673586752618064149731246452820837796534516482006003733561601294120458071486818954313381597697269792628867078069823477421711063687908782677885934387595302095468829274553961058668632919039428981310918947838551000784459821335568709671827043927478415793103036169438678678041120297448535550291854456070291910759256787362492017098184940052887767860343781490305662719797910456279812222300172462233526665696182716044763199656893273597397476535502843764893094169835773744681814829068976128 223319694007251933974284006942692638436195609591935494826214747922175207117683534674103077522917785499287835770640381363218619386828634265267469560650977139000417144220656852968054652382673441755880062572194608292392814630835232775602526445075820935171990770004158186879315017673100663344125943732198064064782558682792977706637699379177405885088545999180028581824524541490456952004411734610322431944602754322865240512808764475731815183543401684631724452696927047691034419393426737265255296826353157153527884906141898533980094960752448985813259701757907932284197492473015235952841973509438240174088288195920045058164253253893436435215216242154690476269931578810355934729214016444352472224957048678653481195888212959746819244340021228082788511673323335028673899278357986811907595865178471132628129639851288220473261860776097281165492000948770574809220745720655527141199895955330791141377821739607564635058734206964629831864455625042624935948035498001346977364113369891671666086652135632314295656347144870550104733790476631822976745534801876680157912824902082723254278843526883719200824734413815518118758211127806274160708734239736961385339025839542260910781700593090074722538928411111991974036530026527963123527233171021118820364026848544591458800425075548136847781163358669288596410949956626426334715617130759547264351282216388861790575337919382175589159527833821757957063562480050421067255959786137340510068378847150647843174515224083744361388135995197054577778312173851561182790378139064182496837818029191890209244272638864126637915815765589763184479209804488138547138586325726045130848412309916269734023488114564489914295177111944096099071586449037221734063741435148908094069995374882317199165370948831924929828004904262588370047676192574370001467330722605217878153330140827357709308151151031985026877109070659420875100905083178499141835696088710036209325492409777265938692346781815844204643239814172072807434206081737723000082108736200404397089946676205543119508439156414858792320624747944083836801527524313235918587082614983630290238586102142784904023770984937150223453341984438513377181555376716321058225840372844544 (by decide +kernel) (by decide +kernel)
theorem c344 : No 3 7 138789555160578 := fromTwo 43 38 791547525460764735422817691555393483012899047915368783134568016614910853120 (by decide +kernel)
theorem c345 : No 3 7 103605317289474 := fromTwo 43 8 14134776531391161312049958204681650418430409274390880156025469537831878656 (by decide +kernel)
theorem c347 : No 3 7 139193282610690 := fromTwo 43 1 2190495666738061550025166330594686537181293370923333260665912205246464 (by decide +kernel)
theorem c349 : No 3 7 138788481680898 := fastEnergy 127680787777024 87167077 0 2 39216710 0 2 (by decide +kernel)
theorem c350 : No 3 7 104216184772098 := fromTwo 43 1 800383877140341511015027753517833632255040635502207687889018764258583773184 (by decide +kernel)
theorem c352 : No 3 7 104215136065026 := fromTwo 43 1 800383877140341511015027753517833632255040635502207687889018764258583773184 (by decide +kernel)
theorem c353 : No 3 7 104078804145666 := fromTwo 43 106 11399521599413839169177435403540630601856 (by decide +kernel)
theorem c355 : No 3 7 103810335135234 := fromTwo 43 73 3019522254243658382759130594739678481445750298960788036833732111368192 (by decide +kernel)
theorem c356 : No 3 7 68909363779074 := fromTwo 43 9 339427885335159927066041293946280319176234803885535379527054262709482684422 (by decide +kernel)
theorem c358 : No 3 7 138651579862530 := fastEnergy 13229606699008 0 16917008 3 72631398 135168 3 (by decide +kernel)
theorem c360 : No 3 7 203325670838850 := fastEnergy 584155414528 37774641 0 2 105264486 0 2 (by decide +kernel)
theorem c361 : No 3 7 134597604168258 := fastEnergy 19929493405698 24576 17826048 2 88356453 0 2 (by decide +kernel)
theorem c362 : No 3 7 202852687563330 := fromTwo 43 1 43939712147706765346850525962453664912716488111248293756935 (by decide +kernel)
theorem c363 : No 3 7 134391508649538 := fromTwo 43 38 791547525460764735422817691555393483012899047915368783134568016614910853120 (by decide +kernel)
theorem c364 : No 3 7 134253533351490 := fastEnergy 8831560187904 0 16917008 3 89408614 135168 3 (by decide +kernel)
theorem c366 : No 3 7 251723485569570 := fromTwo 43 29 3451715674942506439728942007681697803204215613678004746246115573137408 (by decide +kernel)
theorem c379 : No 3 7 68369514814482 := fromTwo 43 49 10601102608630306340481875871236211215094229490936603748056996962866561024 (by decide +kernel)
theorem c381 : No 3 7 130132692460050 := fromTwo 43 1 143671457112282296860809791926904085194483290966327296 (by decide +kernel)
theorem c383 : No 3 7 121405319434770 := fromTwo 43 187 43422033511180063576520068102084137293175592122376160658068246354949543297024 (by decide +kernel)
theorem c385 : No 3 7 68643817935378 := fastEnergy 8796130770962 52450326 0 2 90588772 0 2 (by decide +kernel)
theorem c387 : No 3 7 68774311647762 := fromSeven 31 74931711412689351555000930502904212261838653375871401354321583165521954423493899587688003664805901890588286395135975548605147371851887581462048049349297273467595421307180980721958074964048672279893408391019096525647488109217999038833758967371453369347859136720873105901179217874305024 43 557 3503647773637322654845744493133266381943302008373937107809844314141904535501582188604006948034655191868895467685794098942527522351870564810914213345008117935495225718744290360746147584865885741013077062232372153668738981060026437047194323728394665575975080687164379718174529206440231861999471166153461581036182986275819836665716765608831011782044494517854090112594098774189651988301281128763204695957309594581250899642959962046464 77433798881453666429052286851599562619799773387496983625691231528656397488450591405159888379115094813479062542105496838414025038131951464706996767166300445276199609111287499178152236908272141118775514250893027162086378655976628948940075618593311875632763805420617022102433519838410457128616813876013957388391640134709273034400942200371461313655763390352690201200451379217069440334281421791778462839737131064087835780402166150751028545653748685729664351040400752829299174481655710665795631531859345977789604709355294367307837428501856374480250369160471127436165116366994734373956433161354057093586159741910821785726321065002463548365756086207914384264026942836048460869550392180302705718253936269798159818348291618131803427732329135303263406730922766467766837662880785363648359928635426092999551754407216413390275772391535228926307802629436072557612983080877906512120022808881156207970862381235522577138239140192518637214676751776831716753887626968076332281529952701054581535275331279928351924366326821816834421868057162372529106354590527076146617592377709644601091232827902421576950864316807016491270502373580445548411544904705973236945544874486144963713113372772775797530498623022796298457769297424655443502780102730312223364909805514268261009776695890262789322001206709570010296628366143940882080751725170370087487002034044693706511153464682028514205272901446702656887589000711468133242982164305103824255791538483287317355298736089638041927068897354486937622264626663209048029693354216389936116761226320404338466294773972532666654062558149076659057011528296923936917945416147080449448677195965312660003417285262927530129125741672407726082893571444866422813364262267572306696252437322230335070034359042027181867140147912689854863606530521318114812676280072898115640730664877025532104912499016995479247870066494227878185659968478270425875014797231065150832678069659731737064899989728976462365034132636434549884655466901427838155122476210950779359150465255694824066260044626235621918206867739157250432456857600805843533586324470043112431046814711619787782812779459486299153311612775300650252395309034620864906671656391746587628580214450480067680160711260604377538777765279033012222812034620580445847871735894406929619826665958720460190420524725484296549138809492892000936179408397658611613243404916935401827725847795184213428303415298225200359224307438339063255849992627855859907431235621819243638486852651890133692570852444393420079594070195052867104967938832487338823933562959010953213088431992649920354037517154662099332196030152132498765835854837233245831038037667801656265253223169221255706445824 (by decide +kernel) (by decide +kernel)
theorem c388 : No 3 7 68369510717970 := fastEnergy 2390149300736 6627651 0 2 104097366 0 2 (by decide +kernel)
theorem c393 : No 3 7 68437722416658 := fromSeven 29 225489417050209808769307985720009407747824634294258516770577522817520137676576396826940862504971677064066701045190023813701610767251493331031728802698321411222580866434971987744123491325162833957965183975418226644491441269783907891639519836595404800 53 265 7687689784687171850254435057620256597781148027541433968066814789210845445419325485983249882952815259765137923206523511517326223377473550865717059731896745800623283687347445752083043550492347848269218711958508856404224213185204380341190669131088799784213714816862418499288297778135979865188969544293260089232982991518949286574535924990730746119362005182731987374249269973676096631360462624260617982822233342991309082527763955881105729799022722846735195261708194831077034353684580280460739639703462447993412093997374181661497073042366398464 5977715602057980109970682607660640650315044397414715775645912405104350643233536215542555053957211470989719487539826739636351600470368836808646348421960958529507388167205895035635451199091622911676693883520560733484428219272039050616746135415641438968687492914288945383071060697438615770328121246494651012559468326259807278242703473900900318152003962926771269872831634537416779852369647778792052736205244018383118875147378396816007780982722687361074050121834686414527331611873455576041215243169462623380820289784176598253725899706681187679516762361875558516976518704579076827987768193027591782707022783182678572103391887053128638796950551343683375891351132248513791374189398662936368825222414355026234681743249601991258637740569875526143631653732297419581952859289725793603017689150376532150851721380278313207527218528997676225883376030467176751055580447450161984858704962585166963629497771862171736342153316157379140682652294112576508371804390611520007265899052761410748315771684844696610458936411749138874192251987607233403756181431055647326847034303892369072053193705364737135898445224678799844740820741580376908407266196866373665490510078638370413866008401170443334298437657287945316322884149818975874107748808219001301218593564985322705445627608765950835725550350163724495129839504015321103728705374035895351123817292117307635477416977236821128675107842639728169354126249180524248724627487901366074924732972518148171299091398932329504294985118311186824392066669930791579641057327116976460526891751273714527684154692532582833723898548711894111482107351012192552574475780336718773527130409215126352775482714189315872960511888085050171817418457523630874122299601513113836403325548455223905697021166212484484426560456915167158731608759693921145397096239950391295529932510156479467113223510354007876808178544788373165241246933595024188995408987468846726461906331547823522805895080162717873726819207753249088459210906027475071510686096750358113470539679533135065863362445301776628521660849174911911261414813139624423357030489579584607372080370098867590941160600518587438288186647730846069274320552560952925682561296803918530347860535399266747121864672398604072048575323692147584289584771439286735843687073751284076040619424926355343424223272266861945898413711076104834720466944 (by decide +kernel) (by decide +kernel)
theorem c394 : No 3 7 68772730394130 := fastEnergy 2217813737474 4600341 0 2 106128997 0 2 (by decide +kernel)
theorem c396 : No 3 7 68299747118610 := fromTwo 43 25 791548347739009528473790709680164775104306261951112100547031763614631723008 (by decide +kernel)
theorem c415 : No 3 7 103605315192330 := fastEnergy 72576357384706 0 35786752 3 71590980 34603536 3 (by decide +kernel)
theorem c418 : No 3 7 251620406862342 := fastEnergy 1581056 1193556 0 2 107373654 0 2 (by decide +kernel)
theorem c422 : No 3 7 198454104433158 := fromSeven 32 88399460094738154305681897334651536335168239770495756174876696414304007466893551772618120494800089577689474093311314150005147396952420302176937668961231449743011483772351043446640374907476776810293615047585592974003417052105730906985146818158522444668937485835436823219597912933260443976564081705844736 43 731 18944923824860020005159545934423369459575324389621915759634552682156875318568615739927388924834842835923954702230800013057507348538155221514232766307569792143173264916355700878392011691144041765806440634573319366367529751682194772355271587986560609047450775727217259040991610315238585608202019942088117559280327654532689280188972215442435328488467792501758064266806154091728415086506275103972484023624773612961429229933307901652787454534827517442776754489917440 37405728144062753309025106040134828436982458626141813882555785966809497204252349329141533503933016754819871919374864866818912616205803889466959983709166626794668573664852767086331922501512049494506631055870957348850672073814880944238451593203748033397873705163511048793822185405436572494488997758447331218455400457547711750501122537733778781142265060085607149163191545779063708443626847723680440303577780654029928623823835729488144486649079431986630675791534169783765908742444992736243884178784272768364482578537925065570014912999108751216845842096842866451714829638574522123976682793264109100353228186379288647413802522581142261561310670815256747049936038817263521545884864747599402021041555687583172805875396326446284454955706148160725170100329014104436388872926657009310159039061493503633475875870252190483133390629672341827226452277567260508333422584902896229411727792970282576620834119451162474642382089525850050946013129281227024415135672443383660777023865531698013578536686878427667238263505138158918759623795075344378204422859284101350772250357089357963329158940251555267523287556190049016920847968647812970731499157563381227339107928256254218554812176563118096832141782175214979373195778934090883920003244166435408865139006055737406395582765467773648533499390071733127497741723602145164687510870727063362350732405476001974972074543625863769466398613384687164829752812749159465845908043382531048754539387091704721611801936034823716328452716347286181103305579363436446577379325151082653779576325844722562746906517916154445500405720807748616981572609145333329826334422412166261297406110623242480168735411087929624238908754776710723465771217945317877599000504540130714154613311217099421677639324314859859497544382537967040665838847279487631672300210750878221686319448793074007719246477127132012696818572612092838006135070024418389560011146223634934708278908255936333555232877396256944322096880570314684194395199190408020462198958603297128566085508698418881194530305804495133635764555616940524934562833403188551668494845310681450443704911509691124679096754376518448729143407104975163759652812036139957250260378407299677118561149736592273934729935932386235962980841316104846536713738012171392805554253156177757696722516435576518577421340858835973760384695103374086263166380619945735149721303001370371360364578113593623469237266388955701748236056900684369424819456009771772638029587194550353481578255233392457157850523616341365475770600113609292376126568817986262576950557019699002020440235645236108784278327054185026639270311177558317947240794395181839076799418810512805284859270445723963841599616530825056492540725193461958824180377005559500247216113863812364423363134116356994413717592156296854526704423416501112461458035991814335531011608422412629263973253009901568 (by decide +kernel) (by decide +kernel)
theorem c436 : No 3 7 68574830529030 := fastEnergy 26457036292102 70341126 0 2 72762980 0 2 (by decide +kernel)
theorem c441 : No 3 7 68505037576710 := fastEnergy 26038898688 17179971 0 2 107177046 0 2 (by decide +kernel)
theorem c449 : No 3 7 68841718285830 := fastEnergy 103284736 33645891 0 2 107361638 0 2 (by decide +kernel)
theorem c452 : No 3 7 68771925333510 := fastEnergy 61573188026374 87302406 0 2 56976996 0 2 (by decide +kernel)
theorem c453 : No 3 7 86081250400782 := fromTwo 43 30 50659041629480715544273726246872427687660998014322046130143488681587041632256 (by decide +kernel)
theorem c454 : No 3 7 85944918481422 := fastEnergy 83734955032576 106119696 0 2 54875750 0 2 (by decide +kernel)
theorem c455 : No 3 7 216159229715982 := fastEnergy 4503004774400 72757776 0 2 88303206 0 2 (by decide +kernel)

theorem n0 : No 3 7 280345146605696 := fork 5 6 0 48561314110648848 c0 c0 (by decide +kernel)
theorem n1 : No 3 7 209993582297216 := fork 5 6 48561314110648848 47505782931272208 c1 c0 (by decide +kernel)
theorem n2 : No 3 7 280362326474880 := fork 4 6 0 0 n0 n1 (by decide +kernel)
theorem n3 : No 3 7 280370916409472 := fork 4 5 0 56477797845381648 n2 n2 (by decide +kernel)
theorem n4 : No 3 7 245160908734592 := fork 5 6 56972578078802448 47505782931272208 c2 c3 (by decide +kernel)
theorem n5 : No 3 7 244619742855296 := fork 5 6 56411827146670608 39061533628969488 c2 c2 (by decide +kernel)
theorem n6 : No 3 7 245169498669184 := fork 4 5 0 0 n4 n5 (by decide +kernel)
theorem n7 : No 3 7 174817934360704 := fork 5 6 47406826867999248 47406826867999248 n4 n0 (by decide +kernel)
theorem n8 : No 3 7 245186678538368 := fork 4 6 0 0 n6 n7 (by decide +kernel)
theorem n9 : No 3 7 280371050627200 := fork 3 6 0 0 n3 n8 (by decide +kernel)
theorem n10 : No 3 7 242712844484736 := fork 4 5 39523328527319568 56411827146670608 n5 n1 (by decide +kernel)
theorem n11 : No 3 7 244911867740288 := fork 5 6 0 48561314110648848 n10 n10 (by decide +kernel)
theorem n12 : No 3 7 280096239829120 := fork 3 6 48561314110648848 0 n8 n11 (by decide +kernel)
theorem n13 : No 3 7 280371117736064 := fork 3 5 0 0 n9 n12 (by decide +kernel)
theorem n14 : No 3 7 280371151290496 := fork 3 4 0 56972578078802448 n13 n13 (by decide +kernel)
theorem n15 : No 3 7 262752961609856 := fork 5 6 57003501843391248 48559252526342928 c6 c7 (by decide +kernel)
theorem n16 : No 3 7 262211795730560 := fork 5 6 56475736261075728 47503721346966288 c6 c9 (by decide +kernel)
theorem n17 : No 3 7 262761551544448 := fork 4 5 0 0 n15 n16 (by decide +kernel)
theorem n18 : No 3 7 190210963980416 := fork 4 5 39059472044663568 39587237641724688 c9 c7 (by decide +kernel)
theorem n19 : No 3 7 51672498880640 := fork 4 5 47406826867999248 38962577565696528 c8 c8 (by decide +kernel)
theorem n20 : No 3 7 192409987235968 := fork 5 6 0 0 n18 n19 (by decide +kernel)
theorem n21 : No 3 7 262778731413632 := fork 4 6 0 0 n17 n20 (by decide +kernel)
theorem n22 : No 3 7 260296307425408 := fork 4 6 56477797845381648 38962577565696528 c4 c10 (by decide +kernel)
theorem n23 : No 3 7 260304897360000 := fork 4 5 0 56411827146670608 n22 n15 (by decide +kernel)
theorem n24 : No 3 7 121749252391040 := fork 4 5 46879061286605328 39589299226030608 c10 c5 (by decide +kernel)
theorem n25 : No 3 7 121766432260224 := fork 4 6 0 29982316328936208 n24 n18 (by decide +kernel)
theorem n26 : No 3 7 262503920615552 := fork 5 6 0 0 n23 n25 (by decide +kernel)
theorem n27 : No 3 7 262778798522496 := fork 3 5 0 0 n21 n26 (by decide +kernel)
theorem n28 : No 3 7 192124472574080 := fork 5 6 30551313644544528 29990562682921488 c5 c6 (by decide +kernel)
theorem n29 : No 3 7 262493216751744 := fork 4 6 56972578078802448 0 n16 n28 (by decide +kernel)
theorem n30 : No 3 7 262501806686336 := fork 4 5 0 56477797845381648 n29 n29 (by decide +kernel)
theorem n31 : No 3 7 262776684593280 := fork 3 5 56477797845381648 0 n26 n30 (by decide +kernel)
theorem n32 : No 3 7 262778832076928 := fork 3 4 0 0 n27 n31 (by decide +kernel)
theorem n33 : No 3 7 225369801146496 := fork 3 4 55917046915093008 56972578078802448 n24 n18 (by decide +kernel)
theorem n34 : No 3 7 225378391081088 := fork 4 5 0 56477797845381648 n33 n33 (by decide +kernel)
theorem n35 : No 3 7 227577414336640 := fork 5 6 0 38954331211711248 n34 n21 (by decide +kernel)
theorem n36 : No 3 7 157225850028160 := fork 5 6 47398580514013968 47398580514013968 n21 n3 (by decide +kernel)
theorem n37 : No 3 7 227594594205824 := fork 4 6 0 0 n35 n36 (by decide +kernel)
theorem n38 : No 3 7 262778966294656 := fork 3 6 0 0 n32 n37 (by decide +kernel)
theorem n39 : No 3 7 280371152339072 := fork 2 6 0 0 n14 n38 (by decide +kernel)
theorem n40 : No 3 7 225249441923200 := fork 4 6 37907046401987088 38921345862874128 c11 c5 (by decide +kernel)
theorem n41 : No 3 7 260433814012032 := fork 3 6 20488720649365008 0 n24 n40 (by decide +kernel)
theorem n42 : No 3 7 260433847566464 := fork 3 4 0 56972578078802448 n41 n41 (by decide +kernel)
theorem n43 : No 3 7 260442437501056 := fork 4 5 0 30545128890589968 n42 n26 (by decide +kernel)
theorem n44 : No 3 7 260167626702976 := fork 4 5 39517143773365008 56405642392716048 n26 n8 (by decide +kernel)
theorem n45 : No 3 7 260442504609920 := fork 3 5 0 0 n43 n44 (by decide +kernel)
theorem n46 : No 3 7 262641527865472 := fork 5 6 0 48561314110648848 n45 n45 (by decide +kernel)
theorem n47 : No 3 7 280233713909888 := fork 2 6 48561314110648848 0 n38 n46 (by decide +kernel)
theorem n48 : No 3 7 280371152863360 := fork 2 5 0 0 n39 n47 (by decide +kernel)
theorem n49 : No 3 7 262614684582016 := fork 3 4 30580175825691408 56968454910133008 n30 n11 (by decide +kernel)
theorem n50 : No 3 7 192262885392512 := fork 5 6 21049471581496848 20977316097439248 c4 c6 (by decide +kernel)
theorem n51 : No 3 7 191988074594432 := fork 5 6 19923846549427728 19855814235018768 c10 c5 (by decide +kernel)
theorem n52 : No 3 7 192262952501376 := fork 3 5 0 0 n50 n51 (by decide +kernel)
theorem n53 : No 3 7 154879691374720 := fork 3 5 19855814235018768 19855814235018768 c10 c9 (by decide +kernel)
theorem n54 : No 3 7 157078714630272 := fork 5 6 0 29916345631204368 n53 n5 (by decide +kernel)
theorem n55 : No 3 7 192263086719104 := fork 3 6 0 0 n52 n54 (by decide +kernel)
theorem n56 : No 3 7 189787071627392 := fork 3 6 19923846549427728 28337172071474448 c9 c8 (by decide +kernel)
theorem n57 : No 3 7 190061949534336 := fork 3 5 39589299226030608 0 n53 n56 (by decide +kernel)
theorem n58 : No 3 7 51523484434560 := fork 3 6 29916345631204368 46804844234888208 n16 n1 (by decide +kernel)
theorem n59 : No 3 7 192260972789888 := fork 5 6 0 0 n57 n58 (by decide +kernel)
theorem n60 : No 3 7 192263120273536 := fork 3 4 0 0 n55 n59 (by decide +kernel)
theorem n61 : No 3 7 262631864451200 := fork 4 6 0 0 n49 n60 (by decide +kernel)
theorem n62 : No 3 7 262640454385792 := fork 4 5 0 56477797845381648 n61 n61 (by decide +kernel)
theorem n63 : No 3 7 280232640430208 := fork 2 6 47505782931272208 0 n46 n62 (by decide +kernel)
theorem n64 : No 3 7 280370079383680 := fork 2 5 56477797845381648 0 n47 n63 (by decide +kernel)
theorem n65 : No 3 7 280371153125504 := fork 2 4 0 0 n48 n64 (by decide +kernel)
theorem n66 : No 3 7 280371153256576 := fork 2 3 0 57003501843391248 n65 n65 (by decide +kernel)
theorem n67 : No 3 7 271549053591680 := fork 5 6 57005434578678048 48561185261629728 c27 c29 (by decide +kernel)
theorem n68 : No 3 7 271007887712384 := fork 5 6 56477668996362528 47505654082253088 c27 c32 (by decide +kernel)
theorem n69 : No 3 7 271557643526272 := fork 4 5 0 0 n67 n68 (by decide +kernel)
theorem n70 : No 3 7 199007055962240 := fork 4 5 39061404779950368 39589170377011488 c32 c29 (by decide +kernel)
theorem n71 : No 3 7 60468590862464 := fork 4 5 646962516927574 646970570974294 c7 c7 (by decide +kernel)
theorem n72 : No 3 7 201206079217792 := fork 5 6 0 0 n70 n71 (by decide +kernel)
theorem n73 : No 3 7 271574823395456 := fork 4 6 0 0 n69 n72 (by decide +kernel)
theorem n74 : No 3 7 269092399407232 := fork 4 6 56477668996362528 38962577565696528 c28 c21 (by decide +kernel)
theorem n75 : No 3 7 269100989341824 := fork 4 5 0 56411827146670608 n74 n67 (by decide +kernel)
theorem n76 : No 3 7 130545344372864 := fork 4 5 46879061286605328 39589170377011488 c21 c30 (by decide +kernel)
theorem n77 : No 3 7 60193780064384 := fork 4 5 38962448716677408 38962448716677408 c37 c36 (by decide +kernel)
theorem n78 : No 3 7 130562524242048 := fork 4 6 0 0 n76 n77 (by decide +kernel)
theorem n79 : No 3 7 271300012597376 := fork 5 6 0 0 n75 n78 (by decide +kernel)
theorem n80 : No 3 7 271574890504320 := fork 3 5 0 0 n73 n79 (by decide +kernel)
theorem n81 : No 3 7 200920564555904 := fork 5 6 30551184795525408 29990433833902368 c30 c35 (by decide +kernel)
theorem n82 : No 3 7 271289308733568 := fork 4 6 56972578078802448 0 n68 n81 (by decide +kernel)
theorem n83 : No 3 7 271297898668160 := fork 4 5 0 56477797845381648 n82 n82 (by decide +kernel)
theorem n84 : No 3 7 271572776575104 := fork 3 5 56477797845381648 0 n79 n83 (by decide +kernel)
theorem n85 : No 3 7 271574924058752 := fork 3 4 0 0 n80 n84 (by decide +kernel)
theorem n86 : No 3 7 234165893128320 := fork 3 4 55917046915093008 56972578078802448 n76 n70 (by decide +kernel)
theorem n87 : No 3 7 234174483062912 := fork 4 5 0 56477797845381648 n86 n86 (by decide +kernel)
theorem n88 : No 3 7 95635917299840 := fork 4 5 46878932437586208 38962448716677408 c36 c35 (by decide +kernel)
theorem n89 : No 3 7 95361106501760 := fork 4 5 46878932437586208 37906917552967968 c37 c35 (by decide +kernel)
theorem n90 : No 3 7 95635984408704 := fork 3 5 0 0 n88 n89 (by decide +kernel)
theorem n91 : No 3 7 95633870479488 := fork 4 5 56972578078802448 56972578078802448 n71 n77 (by decide +kernel)
theorem n92 : No 3 7 95636017963136 := fork 3 4 0 0 n90 n91 (by decide +kernel)
theorem n93 : No 3 7 236373506318464 := fork 5 6 0 0 n87 n92 (by decide +kernel)
theorem n94 : No 3 7 25284352991360 := fork 4 5 3450717201310774 3450725255357494 c3 c3 (by decide +kernel)
theorem n95 : No 3 7 25009542193280 := fork 4 5 38954331211711248 3450982954439734 c34 c3 (by decide +kernel)
theorem n96 : No 3 7 25284420100224 := fork 3 5 0 0 n94 n95 (by decide +kernel)
theorem n97 : No 3 7 25284453654656 := fork 3 4 0 56972578078802448 n96 n96 (by decide +kernel)
theorem n98 : No 3 7 166021942009984 := fork 5 6 56477797845381648 0 n92 n97 (by decide +kernel)
theorem n99 : No 3 7 236390686187648 := fork 4 6 0 0 n93 n98 (by decide +kernel)
theorem n100 : No 3 7 271575058276480 := fork 3 6 0 0 n85 n99 (by decide +kernel)
theorem n101 : No 3 7 269229771776128 := fork 4 6 57003501843391248 39059472044663568 c12 c19 (by decide +kernel)
theorem n102 : No 3 7 234045533905024 := fork 4 6 55884061565276688 38954331211711248 c13 c39 (by decide +kernel)
theorem n103 : No 3 7 269229905993856 := fork 3 6 0 0 n101 n102 (by decide +kernel)
theorem n104 : No 3 7 269229939548288 := fork 3 4 0 56972578078802448 n103 n103 (by decide +kernel)
theorem n105 : No 3 7 268688605896832 := fork 4 6 39523328527319568 39523328527319568 c17 c16 (by decide +kernel)
theorem n106 : No 3 7 268688639451264 := fork 3 4 0 55877876811322128 n105 n101 (by decide +kernel)
theorem n107 : No 3 7 233487221710976 := fork 3 4 39523328527319568 30551313644544528 c18 c14 (by decide +kernel)
theorem n108 : No 3 7 163135657402496 := fork 3 4 37898800048001808 29454550746620688 c44 c43 (by decide +kernel)
theorem n109 : No 3 7 233504401580160 := fork 4 6 0 0 n107 n108 (by decide +kernel)
theorem n110 : No 3 7 268688773668992 := fork 3 6 0 0 n106 n109 (by decide +kernel)
theorem n111 : No 3 7 269238529482880 := fork 4 5 0 0 n104 n110 (by decide +kernel)
theorem n112 : No 3 7 268963718684800 := fork 4 5 56972578078802448 56405642392716048 n110 n73 (by decide +kernel)
theorem n113 : No 3 7 269238596591744 := fork 3 5 0 0 n111 n112 (by decide +kernel)
theorem n114 : No 3 7 130407905943680 := fork 4 5 29495782465167888 39523328527319568 c20 c15 (by decide +kernel)
theorem n115 : No 3 7 130682783850624 := fork 3 5 55321249050797328 0 n107 n114 (by decide +kernel)
theorem n116 : No 3 7 130682817405056 := fork 3 4 0 56972578078802448 n115 n115 (by decide +kernel)
theorem n117 : No 3 7 60329038504064 := fork 4 5 46870814932620048 37907046401987088 c38 c23 (by decide +kernel)
theorem n118 : No 3 7 60331185987712 := fork 3 4 55321249050797328 0 n108 n117 (by decide +kernel)
theorem n119 : No 3 7 60047785255040 := fork 3 4 38954331211711248 29990562682921488 c42 c22 (by decide +kernel)
theorem n120 : No 3 7 59506619375744 := fork 3 4 37898800048001808 37898800048001808 c40 c41 (by decide +kernel)
theorem n121 : No 3 7 60056375189632 := fork 4 5 0 0 n119 n120 (by decide +kernel)
theorem n122 : No 3 7 60331253096576 := fork 3 5 0 0 n118 n121 (by decide +kernel)
theorem n123 : No 3 7 130699997274240 := fork 4 6 0 0 n116 n122 (by decide +kernel)
theorem n124 : No 3 7 95515759403136 := fork 4 6 56972578078802448 20448906253252128 n122 n92 (by decide +kernel)
theorem n125 : No 3 7 130700131491968 := fork 3 6 0 0 n123 n124 (by decide +kernel)
theorem n126 : No 3 7 271437619847296 := fork 5 6 0 0 n113 n125 (by decide +kernel)
theorem n127 : No 3 7 271575058800768 := fork 2 5 0 0 n100 n126 (by decide +kernel)
theorem n128 : No 3 7 236226303811712 := fork 5 6 46380157902140688 46281201838867728 c20 c23 (by decide +kernel)
theorem n129 : No 3 7 271410675900544 := fork 3 6 55354234400613648 0 n101 n128 (by decide +kernel)
theorem n130 : No 3 7 268936841846912 := fork 3 6 55811906113590288 30479158192858128 c12 c14 (by decide +kernel)
theorem n131 : No 3 7 130398376747136 := fork 3 6 56935469561295888 28333048886158608 c13 c38 (by decide +kernel)
theorem n132 : No 3 7 271135865102464 := fork 5 6 0 0 n130 n131 (by decide +kernel)
theorem n133 : No 3 7 271410743009408 := fork 3 5 0 0 n129 n132 (by decide +kernel)
theorem n134 : No 3 7 271410776563840 := fork 3 4 0 56968454910133008 n133 n79 (by decide +kernel)
theorem n135 : No 3 7 200784166576256 := fork 5 6 19923846549427728 47365595165176848 c20 c45 (by decide +kernel)
theorem n136 : No 3 7 201059044483200 := fork 3 5 55354234400613648 0 n102 n135 (by decide +kernel)
theorem n137 : No 3 7 163675783356544 := fork 3 5 37898800048001808 29355594699072528 c45 c42 (by decide +kernel)
theorem n138 : No 3 7 165874806612096 := fork 5 6 0 19888155322963488 n137 n76 (by decide +kernel)
theorem n139 : No 3 7 201059178700928 := fork 3 6 0 0 n136 n138 (by decide +kernel)
theorem n140 : No 3 7 198857974407296 := fork 3 6 29920468816520208 29920468816520208 c26 c25 (by decide +kernel)
theorem n141 : No 3 7 198583163609216 := fork 3 6 30479158192858128 28300063536342288 c15 c40 (by decide +kernel)
theorem n142 : No 3 7 198858041516160 := fork 3 5 0 0 n140 n141 (by decide +kernel)
theorem n143 : No 3 7 60319442198656 := fork 3 5 46281201838867728 29920468816520208 c25 c24 (by decide +kernel)
theorem n144 : No 3 7 60319576416384 := fork 3 6 0 20943686486672928 n143 n70 (by decide +kernel)
theorem n145 : No 3 7 201057064771712 := fork 5 6 0 0 n142 n144 (by decide +kernel)
theorem n146 : No 3 7 201059212255360 := fork 3 4 0 0 n139 n145 (by decide +kernel)
theorem n147 : No 3 7 271427956433024 := fork 4 6 0 0 n134 n146 (by decide +kernel)
theorem n148 : No 3 7 271436546367616 := fork 4 5 0 56477797845381648 n147 n147 (by decide +kernel)
theorem n149 : No 3 7 271573985321088 := fork 2 5 56477797845381648 0 n126 n148 (by decide +kernel)
theorem n150 : No 3 7 271575059062912 := fork 2 4 0 0 n127 n149 (by decide +kernel)
theorem n151 : No 3 7 236226295554176 := fork 5 6 21575175594194448 46277078653551888 c15 c41 (by decide +kernel)
theorem n152 : No 3 7 235685129674880 := fork 5 6 21540128659093008 20983500867118608 c15 c24 (by decide +kernel)
theorem n153 : No 3 7 236234885488768 := fork 4 5 0 0 n151 n152 (by decide +kernel)
theorem n154 : No 3 7 163684297924736 := fork 4 5 20455735284803088 37272078419117328 c24 c41 (by decide +kernel)
theorem n155 : No 3 7 25145832824960 := fork 4 5 20977316097439248 20449550515123728 c27 c27 (by decide +kernel)
theorem n156 : No 3 7 165883321180288 := fork 5 6 0 0 n154 n155 (by decide +kernel)
theorem n157 : No 3 7 236252065357952 := fork 4 6 0 0 n153 n156 (by decide +kernel)
theorem n158 : No 3 7 271436437446784 := fork 3 6 57003501843391248 0 n83 n157 (by decide +kernel)
theorem n159 : No 3 7 271135722627200 := fork 5 6 21544251828741648 21575175594194448 c17 c18 (by decide +kernel)
theorem n160 : No 3 7 200784158318720 := fork 5 6 21544251828741648 20983500867118608 c18 c22 (by decide +kernel)
theorem n161 : No 3 7 271152902496384 := fork 4 6 0 0 n159 n160 (by decide +kernel)
theorem n162 : No 3 7 270611736617088 := fork 5 6 56372657043878928 56411827146670608 n68 n151 (by decide +kernel)
theorem n163 : No 3 7 271161492430976 := fork 4 5 0 0 n161 n162 (by decide +kernel)
theorem n164 : No 3 7 233778231304320 := fork 4 5 56411827146670608 56405642392716048 n160 n81 (by decide +kernel)
theorem n165 : No 3 7 95222586335360 := fork 4 5 19892922770150928 19857875835049488 c22 c24 (by decide +kernel)
theorem n166 : No 3 7 24871022026880 := fork 4 5 20449550515123728 20383579816412688 c28 c27 (by decide +kernel)
theorem n167 : No 3 7 95239766204544 := fork 4 6 0 0 n165 n166 (by decide +kernel)
theorem n168 : No 3 7 235977254559872 := fork 5 6 0 0 n164 n167 (by decide +kernel)
theorem n169 : No 3 7 271161626648704 := fork 3 6 0 0 n163 n168 (by decide +kernel)
theorem n170 : No 3 7 271436504555648 := fork 3 5 0 0 n158 n169 (by decide +kernel)
theorem n171 : No 3 7 271436538110080 := fork 3 4 0 56972578078802448 n170 n170 (by decide +kernel)
theorem n172 : No 3 7 271573977063552 := fork 2 5 56411827146670608 0 n148 n171 (by decide +kernel)
theorem n173 : No 3 7 271575050805376 := fork 2 4 56972578078802448 0 n149 n172 (by decide +kernel)
theorem n174 : No 3 7 271575059193984 := fork 2 3 0 0 n150 n173 (by decide +kernel)
theorem n175 : No 3 7 251766436192384 := fork 2 3 55354234400613648 57003501843391248 n116 n87 (by decide +kernel)
theorem n176 : No 3 7 251491624476800 := fork 4 5 38962577565696528 39517143773365008 c26 c15 (by decide +kernel)
theorem n177 : No 3 7 251490550997120 := fork 4 5 55352172816250128 29489597711213328 c13 c20 (by decide +kernel)
theorem n178 : No 3 7 251491624738944 := fork 2 4 0 0 n176 n177 (by decide +kernel)
theorem n179 : No 3 7 251345596375168 := fork 2 4 55284140532253968 19923846549427728 c13 c19 (by decide +kernel)
theorem n180 : No 3 7 251354186309760 := fork 4 5 0 55317125881148688 n179 n76 (by decide +kernel)
theorem n181 : No 3 7 251491625263232 := fork 2 5 0 0 n178 n180 (by decide +kernel)
theorem n182 : No 3 7 251481953329280 := fork 2 5 21047409997133328 21544251828741648 c19 c16 (by decide +kernel)
theorem n183 : No 3 7 251483027071104 := fork 2 4 55917046915093008 0 n179 n182 (by decide +kernel)
theorem n184 : No 3 7 250941861191808 := fork 2 5 57003501843391248 56372657043878928 n107 n70 (by decide +kernel)
theorem n185 : No 3 7 251491617005696 := fork 4 5 0 0 n183 n184 (by decide +kernel)
theorem n186 : No 3 7 251491625394304 := fork 2 3 0 0 n181 n185 (by decide +kernel)
theorem n187 : No 3 7 251766503301248 := fork 3 5 0 0 n175 n186 (by decide +kernel)
theorem n188 : No 3 7 251766536855680 := fork 3 4 0 56972578078802448 n187 n187 (by decide +kernel)
theorem n189 : No 3 7 112815720947840 := fork 4 5 20944330748544528 37274140019148048 c45 c24 (by decide +kernel)
theorem n190 : No 3 7 112953159901312 := fork 2 5 56937531145659408 0 n143 n189 (by decide +kernel)
theorem n191 : No 3 7 112943496487040 := fork 2 5 46804844234888208 19888799584835088 c39 c39 (by decide +kernel)
theorem n192 : No 3 7 112402330607744 := fork 2 5 46277078653551888 19857875835049488 c45 c25 (by decide +kernel)
theorem n193 : No 3 7 112952086421632 := fork 4 5 0 0 n191 n192 (by decide +kernel)
theorem n194 : No 3 7 112953160163456 := fork 2 4 0 0 n190 n193 (by decide +kernel)
theorem n195 : No 3 7 113228038070400 := fork 3 5 55354234400613648 0 n122 n194 (by decide +kernel)
theorem n196 : No 3 7 113228029812864 := fork 3 5 57003501843391248 56937531145659408 n92 n122 (by decide +kernel)
theorem n197 : No 3 7 113228038201472 := fork 2 3 0 0 n195 n196 (by decide +kernel)
theorem n198 : No 3 7 113228071755904 := fork 3 4 0 56972578078802448 n197 n197 (by decide +kernel)
theorem n199 : No 3 7 253965560111232 := fork 5 6 0 0 n188 n198 (by decide +kernel)
theorem n200 : No 3 7 183613995802752 := fork 5 6 56477797845381648 29981672067064608 n198 n100 (by decide +kernel)
theorem n201 : No 3 7 253982739980416 := fork 4 6 0 0 n199 n200 (by decide +kernel)
theorem n202 : No 3 7 148429757931648 := fork 5 6 47397936252142368 47397936252142368 n100 n14 (by decide +kernel)
theorem n203 : No 3 7 218798502109312 := fork 4 6 56972578078802448 0 n200 n202 (by decide +kernel)
theorem n204 : No 3 7 253982874198144 := fork 3 6 0 0 n201 n203 (by decide +kernel)
theorem n205 : No 3 7 271575060242560 := fork 2 6 0 0 n174 n204 (by decide +kernel)
theorem n206 : No 3 7 280371153264768 := fork 1 6 0 0 n66 n205 (by decide +kernel)
theorem n207 : No 3 7 251706305736832 := fork 4 6 57001182561047088 38892226001375808 c52 c50 (by decide +kernel)
theorem n208 : No 3 7 251704191807616 := fork 4 6 56966006778708528 46878932437586208 c52 c52 (by decide +kernel)
theorem n209 : No 3 7 251706339291264 := fork 3 4 0 0 n207 n208 (by decide +kernel)
theorem n210 : No 3 7 216504921550976 := fork 3 4 47406698018980128 29885035336262208 c52 c50 (by decide +kernel)
theorem n211 : No 3 7 146153357242496 := fork 3 4 38951625365537328 29979610482762288 c15 c15 (by decide +kernel)
theorem n212 : No 3 7 216522101420160 := fork 4 6 0 0 n210 n211 (by decide +kernel)
theorem n213 : No 3 7 251706473508992 := fork 3 6 0 0 n209 n212 (by decide +kernel)
theorem n214 : No 3 7 269298659553408 := fork 2 6 11481529984557408 0 n194 n213 (by decide +kernel)
theorem n215 : No 3 7 269297417252992 := fork 4 6 56900293779140928 39057152762319408 c51 c53 (by decide +kernel)
theorem n216 : No 3 7 234113179381888 := fork 4 6 30050219795308848 47406698018980128 c53 c46 (by decide +kernel)
theorem n217 : No 3 7 269297551470720 := fork 3 6 0 0 n215 n216 (by decide +kernel)
theorem n218 : No 3 7 269295437541504 := fork 4 6 10780333605737568 56968454910133008 n143 n207 (by decide +kernel)
theorem n219 : No 3 7 269297585025152 := fork 3 4 0 0 n217 n218 (by decide +kernel)
theorem n220 : No 3 7 251686072676480 := fork 3 6 28336785524352288 29920082269398048 c45 c39 (by decide +kernel)
theorem n221 : No 3 7 251688220160128 := fork 3 4 56968454910133008 0 n216 n220 (by decide +kernel)
theorem n222 : No 3 7 181336521633920 := fork 3 4 46315991074084128 46808580873081888 c46 c52 (by decide +kernel)
theorem n223 : No 3 7 181336655851648 := fork 3 6 0 47397936252142368 n222 n176 (by decide +kernel)
theorem n224 : No 3 7 251705400029312 := fork 4 6 0 0 n221 n223 (by decide +kernel)
theorem n225 : No 3 7 269297586073728 := fork 2 6 0 0 n219 n224 (by decide +kernel)
theorem n226 : No 3 7 269298659815552 := fork 2 4 0 0 n214 n225 (by decide +kernel)
theorem n227 : No 3 7 269298659946624 := fork 2 3 0 57003501843391248 n226 n226 (by decide +kernel)
theorem n228 : No 3 7 268756251373696 := fork 4 6 56335033129313088 39484158424527888 c55 c47 (by decide +kernel)
theorem n229 : No 3 7 233572013502592 := fork 4 6 29489597711213328 37799844000453648 c48 c55 (by decide +kernel)
theorem n230 : No 3 7 268756385591424 := fork 3 6 0 0 n228 n229 (by decide +kernel)
theorem n231 : No 3 7 198385527484544 := fork 3 6 37933847012594448 29462668251586848 c49 c47 (by decide +kernel)
theorem n232 : No 3 7 268754271662208 := fork 4 6 28367580453627168 0 n228 n231 (by decide +kernel)
theorem n233 : No 3 7 268756419145856 := fork 3 4 0 0 n230 n232 (by decide +kernel)
theorem n234 : No 3 7 268757492887680 := fork 2 4 10850685170241888 0 n122 n233 (by decide +kernel)
theorem n235 : No 3 7 251165139857536 := fork 4 6 39479519858795568 37799844000453648 c50 c54 (by decide +kernel)
theorem n236 : No 3 7 251163025928320 := fork 4 6 55875299829895728 37939902917529888 c46 c50 (by decide +kernel)
theorem n237 : No 3 7 251165173411968 := fork 3 4 0 0 n235 n236 (by decide +kernel)
theorem n238 : No 3 7 215980935540864 := fork 4 6 28291301800961328 45746607226106448 n228 n120 (by decide +kernel)
theorem n239 : No 3 7 251165307629696 := fork 3 6 0 0 n237 n238 (by decide +kernel)
theorem n240 : No 3 7 251165307891840 := fork 2 4 0 28367580453627168 n239 n219 (by decide +kernel)
theorem n241 : No 3 7 268757493936256 := fork 2 6 0 0 n234 n240 (by decide +kernel)
theorem n242 : No 3 7 268757494067328 := fork 2 3 0 57003501843391248 n241 n241 (by decide +kernel)
theorem n243 : No 3 7 269307249881216 := fork 4 5 0 0 n227 n242 (by decide +kernel)
theorem n244 : No 3 7 269032439083136 := fork 4 5 56972578078802448 21539613261968928 n242 n126 (by decide +kernel)
theorem n245 : No 3 7 269307316990080 := fork 3 5 0 0 n243 n244 (by decide +kernel)
theorem n246 : No 3 7 268895000653952 := fork 4 5 39516628376240928 56405126995591968 n126 n38 (by decide +kernel)
theorem n247 : No 3 7 269169878560896 := fork 3 5 57003501843391248 0 n244 n246 (by decide +kernel)
theorem n248 : No 3 7 269307317514368 := fork 2 5 0 0 n245 n247 (by decide +kernel)
theorem n249 : No 3 7 271506340769920 := fork 5 6 0 48561314110648848 n248 n248 (by decide +kernel)
theorem n250 : No 3 7 280302433792128 := fork 1 6 48561314110648848 0 n205 n249 (by decide +kernel)
theorem n251 : No 3 7 280371153268864 := fork 1 5 0 0 n206 n250 (by decide +kernel)
theorem n252 : No 3 7 253612801456256 := fork 5 6 30439472693928768 27770107522670928 c53 c46 (by decide +kernel)
theorem n253 : No 3 7 253887679363200 := fork 3 5 18800025407723088 0 n210 n252 (by decide +kernel)
theorem n254 : No 3 7 218703441492096 := fork 5 6 47329903970169408 36774592341488208 n231 n119 (by decide +kernel)
theorem n255 : No 3 7 253887813580928 := fork 3 6 0 0 n253 n254 (by decide +kernel)
theorem n256 : No 3 7 271479999625344 := fork 2 6 10918717469905248 0 n116 n255 (by decide +kernel)
theorem n257 : No 3 7 251551351896192 := fork 3 5 28361524550657328 39516628376240928 n208 n189 (by decide +kernel)
theorem n258 : No 3 7 253750375151744 := fork 5 6 0 48561314110648848 n257 n257 (by decide +kernel)
theorem n259 : No 3 7 271342561196160 := fork 2 6 48561314110648848 0 n255 n258 (by decide +kernel)
theorem n260 : No 3 7 271480000149632 := fork 2 5 0 0 n256 n259 (by decide +kernel)
theorem n261 : No 3 7 271480000280704 := fork 2 3 0 57003501843391248 n260 n260 (by decide +kernel)
theorem n262 : No 3 7 271480033835136 := fork 3 4 0 21574789047072288 n261 n148 (by decide +kernel)
theorem n263 : No 3 7 271478960355456 := fork 3 4 30579789278569248 56968068363010848 n148 n46 (by decide +kernel)
theorem n264 : No 3 7 271480034097280 := fork 2 4 0 0 n262 n263 (by decide +kernel)
theorem n265 : No 3 7 198517094676608 := fork 3 6 30542551909163568 29313847614858048 c20 c18 (by decide +kernel)
theorem n266 : No 3 7 198791972583552 := fork 3 5 30472586892764208 0 n252 n265 (by decide +kernel)
theorem n267 : No 3 7 60253373266048 := fork 3 5 11967548435473248 29322480516948288 c52 c49 (by decide +kernel)
theorem n268 : No 3 7 60253507483776 := fork 3 6 0 20976671835567648 n267 n137 (by decide +kernel)
theorem n269 : No 3 7 200990995839104 := fork 5 6 0 0 n266 n268 (by decide +kernel)
theorem n270 : No 3 7 201128434792576 := fork 2 5 12570046513750368 0 n181 n269 (by decide +kernel)
theorem n271 : No 3 7 165806548383872 := fork 5 6 20313228252091968 20444783084643888 c48 c13 (by decide +kernel)
theorem n272 : No 3 7 200990920472704 := fork 3 6 12569917664727648 0 n177 n271 (by decide +kernel)
theorem n273 : No 3 7 59978621319296 := fork 3 6 20315289852122688 10775952705672288 c49 c20 (by decide +kernel)
theorem n274 : No 3 7 200716109674624 := fork 5 6 37933331615470368 0 n177 n273 (by decide +kernel)
theorem n275 : No 3 7 200990987581568 := fork 3 5 0 0 n272 n274 (by decide +kernel)
theorem n276 : No 3 7 201128426535040 := fork 2 5 27807216072548688 0 n224 n275 (by decide +kernel)
theorem n277 : No 3 7 201128434923648 := fork 2 3 0 0 n270 n276 (by decide +kernel)
theorem n278 : No 3 7 181337025345664 := fork 2 3 18762916857845328 12569917664727648 n216 n179 (by decide +kernel)
theorem n279 : No 3 7 181062214023296 := fork 2 3 29320418916917568 10285295642879328 c48 c53 (by decide +kernel)
theorem n280 : No 3 7 180924775594112 := fork 2 3 36669580404733008 20308847383361088 c13 c18 (by decide +kernel)
theorem n281 : No 3 7 181062214547584 := fork 2 5 0 0 n279 n280 (by decide +kernel)
theorem n282 : No 3 7 181337092454528 := fork 3 5 0 0 n278 n281 (by decide +kernel)
theorem n283 : No 3 7 183536115710080 := fork 5 6 0 29981672067064608 n282 n139 (by decide +kernel)
theorem n284 : No 3 7 146152854059136 := fork 2 3 46798015220044848 46769153039880768 n128 n135 (by decide +kernel)
theorem n285 : No 3 7 146015348521088 := fork 2 3 18692436425655888 20312841688262208 c45 c23 (by decide +kernel)
theorem n286 : No 3 7 145740537723008 := fork 2 3 29313718750110528 20308718518613568 c30 c30 (by decide +kernel)
theorem n287 : No 3 7 146015415629952 := fork 3 5 0 0 n285 n286 (by decide +kernel)
theorem n288 : No 3 7 146152854583424 := fork 2 5 0 0 n284 n287 (by decide +kernel)
theorem n289 : No 3 7 148351877838976 := fork 5 6 0 47397936252142368 n288 n42 (by decide +kernel)
theorem n290 : No 3 7 183536249927808 := fork 3 6 0 0 n283 n289 (by decide +kernel)
theorem n291 : No 3 7 201128435972224 := fork 2 6 0 0 n277 n290 (by decide +kernel)
theorem n292 : No 3 7 201126320470144 := fork 2 3 12570046513750368 27807216072548688 n185 n219 (by decide +kernel)
theorem n293 : No 3 7 198514980747392 := fork 3 6 30443595862598208 27668703358379088 c23 c44 (by decide +kernel)
theorem n294 : No 3 7 198789858654336 := fork 3 5 55277569232160048 0 n229 n293 (by decide +kernel)
theorem n295 : No 3 7 60251259336832 := fork 3 5 29876788982276928 27805154487263568 c53 c47 (by decide +kernel)
theorem n296 : No 3 7 25067021465728 := fork 3 5 29876531267527488 27736606760002128 c25 c40 (by decide +kernel)
theorem n297 : No 3 7 60251393554560 := fork 3 6 0 0 n295 n296 (by decide +kernel)
theorem n298 : No 3 7 200988881909888 := fork 5 6 0 0 n294 n297 (by decide +kernel)
theorem n299 : No 3 7 200988882040960 := fork 2 3 0 55351786269127968 n298 n224 (by decide +kernel)
theorem n300 : No 3 7 201126320994432 := fork 2 5 0 0 n292 n299 (by decide +kernel)
theorem n301 : No 3 7 181334977869952 := fork 3 5 10885474407240288 27800644770489168 c53 c55 (by decide +kernel)
theorem n302 : No 3 7 181334969612416 := fork 3 5 20878102369539648 19747967588324928 c48 c46 (by decide +kernel)
theorem n303 : No 3 7 181334978001024 := fork 2 3 0 0 n301 n302 (by decide +kernel)
theorem n304 : No 3 7 181197472462976 := fork 2 3 28194536189683008 18725421774550608 c46 c55 (by decide +kernel)
theorem n305 : No 3 7 180922661664896 := fork 2 3 28196468939711808 19748096453072448 c38 c22 (by decide +kernel)
theorem n306 : No 3 7 181197539571840 := fork 3 5 0 0 n304 n305 (by decide +kernel)
theorem n307 : No 3 7 181334978525312 := fork 2 5 0 0 n303 n306 (by decide +kernel)
theorem n308 : No 3 7 146150739998848 := fork 3 5 29876531267527488 27664451308315728 c18 c44 (by decide +kernel)
theorem n309 : No 3 7 146150740129920 := fork 2 3 0 46270249638708528 n308 n102 (by decide +kernel)
theorem n310 : No 3 7 146013301700736 := fork 3 5 39587237641724688 37791082265072688 n305 n88 (by decide +kernel)
theorem n311 : No 3 7 146150740654208 := fork 2 5 0 0 n309 n310 (by decide +kernel)
theorem n312 : No 3 7 181335112743040 := fork 3 6 0 0 n307 n311 (by decide +kernel)
theorem n313 : No 3 7 42796647643264 := fork 3 6 29981672067064608 20937501733701168 n133 n26 (by decide +kernel)
theorem n314 : No 3 7 183534135998592 := fork 5 6 0 0 n312 n313 (by decide +kernel)
theorem n315 : No 3 7 201126322043008 := fork 2 6 0 0 n300 n314 (by decide +kernel)
theorem n316 : No 3 7 201128469526656 := fork 3 4 0 0 n291 n315 (by decide +kernel)
theorem n317 : No 3 7 198926224783488 := fork 3 5 39589299226030608 39589299226030608 n288 n311 (by decide +kernel)
theorem n318 : No 3 7 198513907398784 := fork 3 6 47505782931272208 55805334813496368 n286 n88 (by decide +kernel)
theorem n319 : No 3 7 180921722402944 := fork 3 6 55277569232160048 55805334813496368 n88 n94 (by decide +kernel)
theorem n320 : No 3 7 198513908447360 := fork 2 6 0 0 n318 n319 (by decide +kernel)
theorem n321 : No 3 7 198788786354304 := fork 3 5 39587237641724688 0 n311 n320 (by decide +kernel)
theorem n322 : No 3 7 198926225307776 := fork 2 5 0 0 n317 n321 (by decide +kernel)
theorem n323 : No 3 7 60387624810624 := fork 2 5 54788973754659408 56968068363010848 n119 n189 (by decide +kernel)
theorem n324 : No 3 7 60387624941696 := fork 2 3 0 57003501843391248 n323 n323 (by decide +kernel)
theorem n325 : No 3 7 60387759159424 := fork 3 6 0 20937501733701168 n324 n79 (by decide +kernel)
theorem n326 : No 3 7 42795574163584 := fork 3 6 29909516616361008 46798015220044848 n79 n8 (by decide +kernel)
theorem n327 : No 3 7 60387760208000 := fork 2 6 0 0 n325 n326 (by decide +kernel)
theorem n328 : No 3 7 201125248563328 := fork 5 6 0 0 n322 n327 (by decide +kernel)
theorem n329 : No 3 7 201127396046976 := fork 3 4 57003501843391248 0 n315 n328 (by decide +kernel)
theorem n330 : No 3 7 201128469788800 := fork 2 4 0 0 n316 n329 (by decide +kernel)
theorem n331 : No 3 7 271497213966464 := fork 4 6 0 0 n264 n330 (by decide +kernel)
theorem n332 : No 3 7 271505803901056 := fork 4 5 0 56477797845381648 n331 n331 (by decide +kernel)
theorem n333 : No 3 7 280301896923264 := fork 1 6 47505782931272208 0 n249 n332 (by decide +kernel)
theorem n334 : No 3 7 280370616400000 := fork 1 5 56477797845381648 0 n250 n333 (by decide +kernel)
theorem n335 : No 3 7 280371153270912 := fork 1 4 0 0 n251 n334 (by decide +kernel)
theorem n336 : No 3 7 271505564826752 := fork 2 3 21576979480516128 57003244145349408 n171 n62 (by decide +kernel)
theorem n337 : No 3 7 236295555185792 := fork 5 6 12567984929386848 45753307408638288 c12 c17 (by decide +kernel)
theorem n338 : No 3 7 235754389306496 := fork 5 6 12532937994285408 11448544619995488 c12 c12 (by decide +kernel)
theorem n339 : No 3 7 236304145120384 := fork 4 5 0 0 n337 n338 (by decide +kernel)
theorem n340 : No 3 7 165952580811904 := fork 5 6 47406826867999248 20976671835567648 n337 n155 (by decide +kernel)
theorem n341 : No 3 7 236321324989568 := fork 4 6 0 0 n339 n340 (by decide +kernel)
theorem n342 : No 3 7 233976273370240 := fork 4 6 12462457579779168 11343017270387808 c55 c47 (by decide +kernel)
theorem n343 : No 3 7 233435107490944 := fork 4 6 12530489861874528 11343017270387808 c38 c43 (by decide +kernel)
theorem n344 : No 3 7 233984863304832 := fork 4 5 0 0 n342 n343 (by decide +kernel)
theorem n345 : No 3 7 95429218335872 := fork 4 5 11901964301571168 11343017270387808 c51 c55 (by decide +kernel)
theorem n346 : No 3 7 95446398205056 := fork 4 6 0 20976671835567648 n345 n154 (by decide +kernel)
theorem n347 : No 3 7 236183886560384 := fork 5 6 0 0 n344 n346 (by decide +kernel)
theorem n348 : No 3 7 236321325513856 := fork 2 5 0 0 n341 n347 (by decide +kernel)
theorem n349 : No 3 7 236157043276928 := fork 5 6 10351524087674208 10322661892760928 c25 c39 (by decide +kernel)
theorem n350 : No 3 7 165805478968448 := fork 5 6 10252439174399328 10316219408332128 c50 c15 (by decide +kernel)
theorem n351 : No 3 7 236174223146112 := fork 4 6 0 0 n349 n350 (by decide +kernel)
theorem n352 : No 3 7 236182813080704 := fork 4 5 0 56477797845381648 n351 n351 (by decide +kernel)
theorem n353 : No 3 7 236320252034176 := fork 2 5 56477797845381648 0 n347 n352 (by decide +kernel)
theorem n354 : No 3 7 236321325776000 := fork 2 4 0 0 n348 n353 (by decide +kernel)
theorem n355 : No 3 7 216504347458688 := fork 2 5 11899516153377888 10281172473230688 c47 c50 (by decide +kernel)
theorem n356 : No 3 7 216503273979008 := fork 2 5 10316477123081568 10322661892760928 c23 c41 (by decide +kernel)
theorem n357 : No 3 7 216504347720832 := fork 2 4 0 0 n355 n356 (by decide +kernel)
theorem n358 : No 3 7 216512937655424 := fork 4 5 0 56477797845381648 n357 n357 (by decide +kernel)
theorem n359 : No 3 7 77974471769216 := fork 4 5 11899516153377888 11439782853157728 c43 c14 (by decide +kernel)
theorem n360 : No 3 7 77837033340032 := fork 4 5 10316219408332128 10281172473230688 c39 c19 (by decide +kernel)
theorem n361 : No 3 7 77974472293504 := fork 2 5 0 0 n359 n360 (by decide +kernel)
theorem n362 : No 3 7 77423642999936 := fork 2 5 10316219408332128 18694498010941008 c42 c43 (by decide +kernel)
theorem n363 : No 3 7 77973398813824 := fork 4 5 29909774331110448 0 n89 n362 (by decide +kernel)
theorem n364 : No 3 7 77974472555648 := fork 2 4 0 0 n361 n363 (by decide +kernel)
theorem n365 : No 3 7 218711960910976 := fork 5 6 0 0 n358 n364 (by decide +kernel)
theorem n366 : No 3 7 148360396602496 := fork 5 6 56477797845381648 20972548666959408 n364 n30 (by decide +kernel)
theorem n367 : No 3 7 218729140780160 := fork 4 6 0 0 n365 n366 (by decide +kernel)
theorem n368 : No 3 7 236321326824576 := fork 2 6 0 0 n354 n367 (by decide +kernel)
theorem n369 : No 3 7 234095451241600 := fork 2 6 10322790741841248 10322661892760928 c21 c37 (by decide +kernel)
theorem n370 : No 3 7 233958012812416 := fork 2 6 10355647257322848 1843478667743254 c32 c7 (by decide +kernel)
theorem n371 : No 3 7 234095451765888 := fork 2 5 0 0 n369 n370 (by decide +kernel)
theorem n372 : No 3 7 95556986666112 := fork 2 6 56931088694645808 56931088694645808 n89 n95 (by decide +kernel)
theorem n373 : No 3 7 236294475021440 := fork 5 6 0 0 n371 n372 (by decide +kernel)
theorem n374 : No 3 7 236295548763264 := fork 2 4 30056533397299728 0 n364 n373 (by decide +kernel)
theorem n375 : No 3 7 233555358841984 := fork 2 6 12530747560956768 10285682206709088 c14 c42 (by decide +kernel)
theorem n376 : No 3 7 233555359366272 := fork 2 5 0 56477797845381648 n375 n369 (by decide +kernel)
theorem n377 : No 3 7 95016893217920 := fork 2 5 11440169416987488 10287743806739808 c38 c25 (by decide +kernel)
theorem n378 : No 3 7 77424708222080 := fork 2 5 10318280992695648 10285682206709088 c21 c32 (by decide +kernel)
theorem n379 : No 3 7 95016894266496 := fork 2 6 0 0 n377 n378 (by decide +kernel)
theorem n380 : No 3 7 235754382621824 := fork 5 6 0 0 n376 n379 (by decide +kernel)
theorem n381 : No 3 7 233554285362304 := fork 2 6 10355776106403168 18762916857845328 c19 c43 (by decide +kernel)
theorem n382 : No 3 7 233554285886592 := fork 2 5 0 56477797845381648 n381 n370 (by decide +kernel)
theorem n383 : No 3 7 77423634742400 := fork 2 5 10318667556525408 3492746142892054 c37 c7 (by decide +kernel)
theorem n384 : No 3 7 95015820786816 := fork 2 6 38962577565696528 0 n356 n383 (by decide +kernel)
theorem n385 : No 3 7 235753309142144 := fork 5 6 0 0 n382 n384 (by decide +kernel)
theorem n386 : No 3 7 235754382883968 := fork 2 4 0 0 n380 n385 (by decide +kernel)
theorem n387 : No 3 7 236304138697856 := fork 4 5 0 0 n374 n386 (by decide +kernel)
theorem n388 : No 3 7 163753549560960 := fork 2 4 46879061286605328 47406826867999248 n343 n349 (by decide +kernel)
theorem n389 : No 3 7 163616111131776 := fork 4 5 47406826867999248 56368276177228848 n356 n89 (by decide +kernel)
theorem n390 : No 3 7 163753550085248 := fork 2 5 0 0 n388 n389 (by decide +kernel)
theorem n391 : No 3 7 163753551133824 := fork 2 6 0 47406826867999248 n390 n373 (by decide +kernel)
theorem n392 : No 3 7 25215086034048 := fork 2 6 20972548666959408 47360827734697008 n83 n11 (by decide +kernel)
theorem n393 : No 3 7 165952574389376 := fork 5 6 0 0 n391 n392 (by decide +kernel)
theorem n394 : No 3 7 236321318567040 := fork 4 6 0 0 n387 n393 (by decide +kernel)
theorem n395 : No 3 7 236321326955648 := fork 2 3 0 0 n368 n394 (by decide +kernel)
theorem n396 : No 3 7 271505699044480 := fork 3 6 0 0 n336 n395 (by decide +kernel)
theorem n397 : No 3 7 216246716005504 := fork 4 6 10775952705672288 11369688984798048 c55 c38 (by decide +kernel)
theorem n398 : No 3 7 233838902049920 := fork 2 6 39523328527319568 0 n338 n397 (by decide +kernel)
theorem n399 : No 3 7 233820648701056 := fork 2 6 10912275017847648 10250506424370528 c14 c19 (by decide +kernel)
theorem n400 : No 3 7 163469084392576 := fork 2 6 10778272005706848 10250248709621088 c47 c23 (by decide +kernel)
theorem n401 : No 3 7 233837828570240 := fork 4 6 0 0 n399 n400 (by decide +kernel)
theorem n402 : No 3 7 233838902312064 := fork 2 4 0 0 n398 n401 (by decide +kernel)
theorem n403 : No 3 7 233847492246656 := fork 4 5 0 21539613261968928 n402 n168 (by decide +kernel)
theorem n404 : No 3 7 233710053817472 := fork 4 5 39523328527319568 56405126995591968 n380 n55 (by decide +kernel)
theorem n405 : No 3 7 233847492770944 := fork 2 5 0 0 n403 n404 (by decide +kernel)
theorem n406 : No 3 7 236046516026496 := fork 5 6 0 48561314110648848 n405 n405 (by decide +kernel)
theorem n407 : No 3 7 233821714185344 := fork 2 4 30584298994360848 39523328527319568 n355 n362 (by decide +kernel)
theorem n408 : No 3 7 163470148828288 := fork 2 4 11341213369439328 10355647257322848 c55 c50 (by decide +kernel)
theorem n409 : No 3 7 145877963832448 := fork 2 4 10285295642879328 10248187124335968 c25 c41 (by decide +kernel)
theorem n410 : No 3 7 163470149876864 := fork 2 6 0 0 n408 n409 (by decide +kernel)
theorem n411 : No 3 7 233838894054528 := fork 4 6 0 0 n407 n410 (by decide +kernel)
theorem n412 : No 3 7 233838894578816 := fork 2 5 0 39523328527319568 n411 n385 (by decide +kernel)
theorem n413 : No 3 7 233297728699520 := fork 2 5 21539613261968928 56405126995591968 n163 n59 (by decide +kernel)
theorem n414 : No 3 7 233847484513408 := fork 4 5 0 0 n412 n413 (by decide +kernel)
theorem n415 : No 3 7 236046507768960 := fork 5 6 0 48561314110648848 n414 n414 (by decide +kernel)
theorem n416 : No 3 7 236046516157568 := fork 2 3 0 0 n406 n415 (by decide +kernel)
theorem n417 : No 3 7 271230888246400 := fork 3 6 48561314110648848 0 n395 n416 (by decide +kernel)
theorem n418 : No 3 7 271505766153344 := fork 3 5 0 0 n396 n417 (by decide +kernel)
theorem n419 : No 3 7 271505799707776 := fork 3 4 0 56972578078802448 n418 n418 (by decide +kernel)
theorem n420 : No 3 7 280301892729984 := fork 1 6 47406826867999248 0 n332 n419 (by decide +kernel)
theorem n421 : No 3 7 280370612206720 := fork 1 5 56411827146670608 0 n333 n420 (by decide +kernel)
theorem n422 : No 3 7 280371149077632 := fork 1 4 56972578078802448 0 n334 n421 (by decide +kernel)
theorem n423 : No 3 7 280371153271936 := fork 1 3 0 0 n335 n422 (by decide +kernel)
theorem n424 : No 3 7 280371153272448 := fork 1 2 0 57005434578678048 n423 n423 (by decide +kernel)
theorem n425 : No 3 7 275947100094656 := fork 5 6 57005555374633473 640777747248214 c248 c27 (by decide +kernel)
theorem n426 : No 3 7 275405934215360 := fork 5 6 56477789792317953 47505774878208513 c248 c259 (by decide +kernel)
theorem n427 : No 3 7 275955690029248 := fork 4 5 0 0 n425 n426 (by decide +kernel)
theorem n428 : No 3 7 203405102465216 := fork 4 5 39061525575905793 640785801294934 c259 c27 (by decide +kernel)
theorem n429 : No 3 7 64866637365440 := fork 4 5 646962516927574 646970570974294 c6 c6 (by decide +kernel)
theorem n430 : No 3 7 205604125720768 := fork 5 6 0 0 n428 n429 (by decide +kernel)
theorem n431 : No 3 7 275972869898432 := fork 4 6 0 0 n427 n430 (by decide +kernel)
theorem n432 : No 3 7 273490445910208 := fork 4 6 644892832437334 38962577565696528 c60 c120 (by decide +kernel)
theorem n433 : No 3 7 273499035844800 := fork 4 5 0 56411827146670608 n432 n425 (by decide +kernel)
theorem n434 : No 3 7 134943390875840 := fork 4 5 46879061286605328 646970570974294 c120 c143 (by decide +kernel)
theorem n435 : No 3 7 64591826567360 := fork 4 5 38962569512632833 646970570974294 c269 c35 (by decide +kernel)
theorem n436 : No 3 7 134960570745024 := fork 4 6 0 0 n434 n435 (by decide +kernel)
theorem n437 : No 3 7 275698059100352 := fork 5 6 0 0 n433 n436 (by decide +kernel)
theorem n438 : No 3 7 275972937007296 := fork 3 5 0 0 n431 n437 (by decide +kernel)
theorem n439 : No 3 7 205318611058880 := fork 5 6 647236323181654 29990554629857793 c143 c267 (by decide +kernel)
theorem n440 : No 3 7 275687355236544 := fork 4 6 56972578078802448 0 n426 n439 (by decide +kernel)
theorem n441 : No 3 7 275695945171136 := fork 4 5 0 56477797845381648 n440 n440 (by decide +kernel)
theorem n442 : No 3 7 275970823078080 := fork 3 5 56477797845381648 0 n437 n441 (by decide +kernel)
theorem n443 : No 3 7 275972970561728 := fork 3 4 0 0 n438 n442 (by decide +kernel)
theorem n444 : No 3 7 238563939631296 := fork 3 4 55917046915093008 56972578078802448 n434 n428 (by decide +kernel)
theorem n445 : No 3 7 238572529565888 := fork 4 5 0 56477797845381648 n444 n444 (by decide +kernel)
theorem n446 : No 3 7 100033963802816 := fork 4 5 647091366007894 38962569512632833 c35 c267 (by decide +kernel)
theorem n447 : No 3 7 99759153004736 := fork 4 5 46879053233541633 37907038348923393 c269 c267 (by decide +kernel)
theorem n448 : No 3 7 100034030911680 := fork 3 5 0 0 n446 n447 (by decide +kernel)
theorem n449 : No 3 7 100031916982464 := fork 4 5 56972578078802448 56972578078802448 n429 n435 (by decide +kernel)
theorem n450 : No 3 7 100034064466112 := fork 3 4 0 0 n448 n449 (by decide +kernel)
theorem n451 : No 3 7 240771552821440 := fork 5 6 0 0 n445 n450 (by decide +kernel)
theorem n452 : No 3 7 29682399494336 := fork 4 5 778903929037654 778911983084374 c2 c2 (by decide +kernel)
theorem n453 : No 3 7 29407588696256 := fork 4 5 38954331211711248 779169682166614 c174 c2 (by decide +kernel)
theorem n454 : No 3 7 29682466603200 := fork 3 5 0 0 n452 n453 (by decide +kernel)
theorem n455 : No 3 7 29682500157632 := fork 3 4 0 56972578078802448 n454 n454 (by decide +kernel)
theorem n456 : No 3 7 170419988512960 := fork 5 6 56477797845381648 0 n450 n455 (by decide +kernel)
theorem n457 : No 3 7 240788732690624 := fork 4 6 0 0 n451 n456 (by decide +kernel)
theorem n458 : No 3 7 275973104779456 := fork 3 6 0 0 n443 n457 (by decide +kernel)
theorem n459 : No 3 7 273627818279104 := fork 4 6 9084890115028069 39059463991599873 c77 c260 (by decide +kernel)
theorem n460 : No 3 7 238443580408000 := fork 4 6 55884053512212993 38962569512632833 c251 c270 (by decide +kernel)
theorem n461 : No 3 7 273627952496832 := fork 3 6 0 0 n459 n460 (by decide +kernel)
theorem n462 : No 3 7 273627986051264 := fork 3 4 0 56972578078802448 n461 n461 (by decide +kernel)
theorem n463 : No 3 7 273086652399808 := fork 4 6 39523328527319568 9190047039369829 c68 c17 (by decide +kernel)
theorem n464 : No 3 7 273086685954240 := fork 3 4 0 55877876811322128 n463 n459 (by decide +kernel)
theorem n465 : No 3 7 237885268213952 := fork 3 4 39517135720301313 645174723150934 c254 c129 (by decide +kernel)
theorem n466 : No 3 7 167533703905472 := fork 3 4 779169682166614 29454550746620688 c43 c178 (by decide +kernel)
theorem n467 : No 3 7 237902448083136 := fork 4 6 0 0 n465 n466 (by decide +kernel)
theorem n468 : No 3 7 273086820171968 := fork 3 6 0 0 n464 n467 (by decide +kernel)
theorem n469 : No 3 7 273636575985856 := fork 4 5 0 0 n462 n468 (by decide +kernel)
theorem n470 : No 3 7 273361765187776 := fork 4 5 56972578078802448 56405642392716048 n468 n431 (by decide +kernel)
theorem n471 : No 3 7 273636643094720 := fork 3 5 0 0 n469 n470 (by decide +kernel)
theorem n472 : No 3 7 134805952446656 := fork 4 5 29495782465167888 39523320474255873 c96 c256 (by decide +kernel)
theorem n473 : No 3 7 135080830353600 := fork 3 5 55321249050797328 0 n465 n472 (by decide +kernel)
theorem n474 : No 3 7 135080863908032 := fork 3 4 0 56972578078802448 n473 n473 (by decide +kernel)
theorem n475 : No 3 7 64727085007040 := fork 4 5 9223153230357349 37907038348923393 c141 c272 (by decide +kernel)
theorem n476 : No 3 7 64729232490688 := fork 3 4 55321249050797328 0 n466 n475 (by decide +kernel)
theorem n477 : No 3 7 64445831758016 := fork 3 4 38954323158647553 9091485624501349 c295 c138 (by decide +kernel)
theorem n478 : No 3 7 63904665878720 := fork 3 4 9089415971345509 37898800048001808 c41 c177 (by decide +kernel)
theorem n479 : No 3 7 64454421692608 := fork 4 5 0 0 n477 n478 (by decide +kernel)
theorem n480 : No 3 7 64729299599552 := fork 3 5 0 0 n476 n479 (by decide +kernel)
theorem n481 : No 3 7 135098043777216 := fork 4 6 0 0 n474 n480 (by decide +kernel)
theorem n482 : No 3 7 29544961065152 := fork 4 5 9223161284404069 9223418983486309 c269 c37 (by decide +kernel)
theorem n483 : No 3 7 29542847135936 := fork 4 5 9223298186609509 37898791994938113 c269 c293 (by decide +kernel)
theorem n484 : No 3 7 29544994619584 := fork 3 4 0 0 n482 n483 (by decide +kernel)
theorem n485 : No 3 7 29261593886912 := fork 3 4 29454542693556993 9223427036611429 c293 c37 (by decide +kernel)
theorem n486 : No 3 7 28720428007616 := fork 3 4 9223418983486309 9223427036611429 c9 c9 (by decide +kernel)
theorem n487 : No 3 7 29270183821504 := fork 4 5 0 0 n485 n486 (by decide +kernel)
theorem n488 : No 3 7 29545061728448 := fork 3 5 0 0 n484 n487 (by decide +kernel)
theorem n489 : No 3 7 99913805906112 := fork 4 6 56972578078802448 0 n480 n488 (by decide +kernel)
theorem n490 : No 3 7 135098177994944 := fork 3 6 0 0 n481 n489 (by decide +kernel)
theorem n491 : No 3 7 275835666350272 := fork 5 6 0 0 n471 n490 (by decide +kernel)
theorem n492 : No 3 7 275973105303744 := fork 2 5 0 0 n458 n491 (by decide +kernel)
theorem n493 : No 3 7 240624350314688 := fork 5 6 46380157902140688 46281193785804033 c96 c272 (by decide +kernel)
theorem n494 : No 3 7 275808722403520 := fork 3 6 55354234400613648 0 n459 n493 (by decide +kernel)
theorem n495 : No 3 7 273334888349888 := fork 3 6 9159364849181029 748511637471574 c77 c129 (by decide +kernel)
theorem n496 : No 3 7 134796423250112 := fork 3 6 56935461508232193 9227421355278949 c251 c141 (by decide +kernel)
theorem n497 : No 3 7 275533911605440 := fork 5 6 0 0 n495 n496 (by decide +kernel)
theorem n498 : No 3 7 275808789512384 := fork 3 5 0 0 n494 n497 (by decide +kernel)
theorem n499 : No 3 7 275808823066816 := fork 3 4 0 56968454910133008 n498 n437 (by decide +kernel)
theorem n500 : No 3 7 205182213079232 := fork 5 6 19923846549427728 47365587112113153 c96 c296 (by decide +kernel)
theorem n501 : No 3 7 205457090986176 := fork 3 5 55354234400613648 0 n460 n500 (by decide +kernel)
theorem n502 : No 3 7 168073829859520 := fork 3 5 37898791994938113 29355586646008833 c296 c295 (by decide +kernel)
theorem n503 : No 3 7 29535364759744 := fork 3 5 9223282079437669 29454550746620688 c144 c175 (by decide +kernel)
theorem n504 : No 3 7 170272853115072 := fork 5 6 0 0 n502 n503 (by decide +kernel)
theorem n505 : No 3 7 205457225203904 := fork 3 6 0 0 n501 n504 (by decide +kernel)
theorem n506 : No 3 7 203256020910272 := fork 3 6 29920460763456513 29920460763456513 c275 c274 (by decide +kernel)
theorem n507 : No 3 7 202981210112192 := fork 3 6 30479150139794433 9192760938791269 c256 c41 (by decide +kernel)
theorem n508 : No 3 7 203256088019136 := fork 3 5 0 0 n506 n507 (by decide +kernel)
theorem n509 : No 3 7 64717488701632 := fork 3 5 46281193785804033 717201339581014 c274 c145 (by decide +kernel)
theorem n510 : No 3 7 29533250830528 := fork 3 5 29916337578140673 9227421355278949 c289 c32 (by decide +kernel)
theorem n511 : No 3 7 64717622919360 := fork 3 6 0 0 n509 n510 (by decide +kernel)
theorem n512 : No 3 7 205455111274688 := fork 5 6 0 0 n508 n511 (by decide +kernel)
theorem n513 : No 3 7 205457258758336 := fork 3 4 0 0 n505 n512 (by decide +kernel)
theorem n514 : No 3 7 275826002936000 := fork 4 6 0 0 n499 n513 (by decide +kernel)
theorem n515 : No 3 7 275834592870592 := fork 4 5 0 56477797845381648 n514 n514 (by decide +kernel)
theorem n516 : No 3 7 275972031824064 := fork 2 5 56477797845381648 0 n491 n515 (by decide +kernel)
theorem n517 : No 3 7 275973105565888 := fork 2 4 0 0 n492 n516 (by decide +kernel)
theorem n518 : No 3 7 240624342057152 := fork 5 6 21575167541130753 46277078653551888 c256 c177 (by decide +kernel)
theorem n519 : No 3 7 240083176177856 := fork 5 6 21540120606029313 682291308413014 c256 c145 (by decide +kernel)
theorem n520 : No 3 7 240632931991744 := fork 4 5 0 0 n518 n519 (by decide +kernel)
theorem n521 : No 3 7 168082344427712 := fork 4 5 682420158414934 37272078419117328 c145 c177 (by decide +kernel)
theorem n522 : No 3 7 29543879327936 := fork 4 5 9225472512766309 9225609416814949 c259 c259 (by decide +kernel)
theorem n523 : No 3 7 170281367683264 := fork 5 6 0 0 n521 n522 (by decide +kernel)
theorem n524 : No 3 7 240650111860928 := fork 4 6 0 0 n520 n523 (by decide +kernel)
theorem n525 : No 3 7 275834483949760 := fork 3 6 57003501843391248 0 n441 n524 (by decide +kernel)
theorem n526 : No 3 7 275533769130176 := fork 5 6 21544251828741648 21577229125494273 c68 c254 (by decide +kernel)
theorem n527 : No 3 7 205182204821696 := fork 5 6 21540120606029313 9126669459734629 c254 c138 (by decide +kernel)
theorem n528 : No 3 7 275550948999360 := fork 4 6 0 0 n526 n527 (by decide +kernel)
theorem n529 : No 3 7 275009783120064 := fork 5 6 56372657043878928 56411827146670608 n426 n518 (by decide +kernel)
theorem n530 : No 3 7 275559538933952 := fork 4 5 0 0 n528 n529 (by decide +kernel)
theorem n531 : No 3 7 238176277807296 := fork 4 5 56411827146670608 56405642392716048 n527 n439 (by decide +kernel)
theorem n532 : No 3 7 99620632838336 := fork 4 5 9161587542990949 752642875854934 c138 c145 (by decide +kernel)
theorem n533 : No 3 7 29269068529856 := fork 4 5 9229877541736549 9229732586463589 c108 c259 (by decide +kernel)
theorem n534 : No 3 7 99637812707520 := fork 4 6 0 0 n532 n533 (by decide +kernel)
theorem n535 : No 3 7 240375301062848 := fork 5 6 0 0 n531 n534 (by decide +kernel)
theorem n536 : No 3 7 275559673151680 := fork 3 6 0 0 n530 n535 (by decide +kernel)
theorem n537 : No 3 7 275834551058624 := fork 3 5 0 0 n525 n536 (by decide +kernel)
theorem n538 : No 3 7 275834584613056 := fork 3 4 0 56972578078802448 n537 n537 (by decide +kernel)
theorem n539 : No 3 7 275972023566528 := fork 2 5 56411827146670608 0 n515 n538 (by decide +kernel)
theorem n540 : No 3 7 275973097308352 := fork 2 4 56972578078802448 0 n516 n539 (by decide +kernel)
theorem n541 : No 3 7 275973105696960 := fork 2 3 0 0 n517 n540 (by decide +kernel)
theorem n542 : No 3 7 256164482695360 := fork 2 3 55354234400613648 57003501843391248 n474 n445 (by decide +kernel)
theorem n543 : No 3 7 255889670979776 := fork 4 5 38962569512632833 39517135720301313 c275 c256 (by decide +kernel)
theorem n544 : No 3 7 255888597500096 := fork 4 5 55352164763186433 29489597711213328 c251 c96 (by decide +kernel)
theorem n545 : No 3 7 255889671241920 := fork 2 4 0 0 n543 n544 (by decide +kernel)
theorem n546 : No 3 7 255743642878144 := fork 2 4 55284132479190273 19923838496364033 c251 c260 (by decide +kernel)
theorem n547 : No 3 7 255752232812736 := fork 4 5 0 55317125881148688 n546 n434 (by decide +kernel)
theorem n548 : No 3 7 255889671766208 := fork 2 5 0 0 n545 n547 (by decide +kernel)
theorem n549 : No 3 7 255879999832256 := fork 2 5 21047401944069633 9192382428029029 c260 c17 (by decide +kernel)
theorem n550 : No 3 7 255881073574080 := fork 2 4 55917046915093008 0 n546 n549 (by decide +kernel)
theorem n551 : No 3 7 255339907694784 := fork 2 5 57003501843391248 56372657043878928 n465 n428 (by decide +kernel)
theorem n552 : No 3 7 255889663508672 := fork 4 5 0 0 n550 n551 (by decide +kernel)
theorem n553 : No 3 7 255889671897280 := fork 2 3 0 0 n548 n552 (by decide +kernel)
theorem n554 : No 3 7 256164549804224 := fork 3 5 0 0 n542 n553 (by decide +kernel)
theorem n555 : No 3 7 256164583358656 := fork 3 4 0 56972578078802448 n554 n554 (by decide +kernel)
theorem n556 : No 3 7 117213767450816 := fork 4 5 20944322695480833 752497920581974 c296 c145 (by decide +kernel)
theorem n557 : No 3 7 117351206404288 := fork 2 5 56937531145659408 0 n509 n556 (by decide +kernel)
theorem n558 : No 3 7 117341542990016 := fork 2 5 46808959367140353 19892914717087233 c270 c270 (by decide +kernel)
theorem n559 : No 3 7 116800377110720 := fork 2 5 46277070600488193 19857867781985793 c296 c274 (by decide +kernel)
theorem n560 : No 3 7 117350132924608 := fork 4 5 0 0 n558 n559 (by decide +kernel)
theorem n561 : No 3 7 117351206666432 := fork 2 4 0 0 n557 n560 (by decide +kernel)
theorem n562 : No 3 7 117626084573376 := fork 3 5 55354234400613648 0 n480 n561 (by decide +kernel)
theorem n563 : No 3 7 117626076315840 := fork 3 5 57003501843391248 56937531145659408 n450 n480 (by decide +kernel)
theorem n564 : No 3 7 117626084704448 := fork 2 3 0 0 n562 n563 (by decide +kernel)
theorem n565 : No 3 7 117626118258880 := fork 3 4 0 56972578078802448 n564 n564 (by decide +kernel)
theorem n566 : No 3 7 258363606614208 := fork 5 6 0 0 n555 n565 (by decide +kernel)
theorem n567 : No 3 7 47274519478464 := fork 3 5 55354234400613648 56937531145659408 n486 n510 (by decide +kernel)
theorem n568 : No 3 7 47272405549248 := fork 3 5 56376780213527568 57003501843391248 n510 n522 (by decide +kernel)
theorem n569 : No 3 7 47274553032896 := fork 3 4 0 0 n567 n568 (by decide +kernel)
theorem n570 : No 3 7 47137047494848 := fork 3 4 55354234400613648 56376780213527568 n485 n503 (by decide +kernel)
theorem n571 : No 3 7 46853646762176 := fork 3 4 38921345862874128 9229869488669029 c175 c108 (by decide +kernel)
theorem n572 : No 3 7 46312480882880 := fork 3 4 9229732586463589 9229603737440869 c32 c259 (by decide +kernel)
theorem n573 : No 3 7 46862236696768 := fork 4 5 0 0 n571 n572 (by decide +kernel)
theorem n574 : No 3 7 47137114603712 := fork 3 5 0 0 n570 n573 (by decide +kernel)
theorem n575 : No 3 7 47274553557184 := fork 2 5 0 0 n569 n574 (by decide +kernel)
theorem n576 : No 3 7 47135940460736 := fork 4 5 9225472512766309 9225609416814949 c269 c269 (by decide +kernel)
theorem n577 : No 3 7 46861129662656 := fork 4 5 9225625523007589 37272070366053633 c144 c289 (by decide +kernel)
theorem n578 : No 3 7 47136007569600 := fork 3 5 0 0 n576 n577 (by decide +kernel)
theorem n579 : No 3 7 47125303705792 := fork 3 5 46277070600488193 9227815956451429 c289 c259 (by decide +kernel)
theorem n580 : No 3 7 46584137826496 := fork 3 5 9225496673005669 9229877541736549 c144 c259 (by decide +kernel)
theorem n581 : No 3 7 47133893640384 := fork 4 5 0 0 n579 n580 (by decide +kernel)
theorem n582 : No 3 7 47136041124032 := fork 3 4 0 0 n578 n581 (by decide +kernel)
theorem n583 : No 3 7 47273480077504 := fork 2 5 56477797845381648 0 n574 n582 (by decide +kernel)
theorem n584 : No 3 7 47274553819328 := fork 2 4 0 0 n575 n583 (by decide +kernel)
theorem n585 : No 3 7 47274512007360 := fork 3 5 57003501843391248 57003501843391248 n455 n488 (by decide +kernel)
theorem n586 : No 3 7 46988930236608 := fork 2 4 57003501843391248 57003501843391248 n503 n510 (by decide +kernel)
theorem n587 : No 3 7 46997520171200 := fork 4 5 0 56477797845381648 n586 n586 (by decide +kernel)
theorem n588 : No 3 7 47272398078144 := fork 3 5 56475736261075728 0 n488 n587 (by decide +kernel)
theorem n589 : No 3 7 47274545561792 := fork 3 4 0 0 n585 n588 (by decide +kernel)
theorem n590 : No 3 7 47274553950400 := fork 2 3 0 0 n584 n589 (by decide +kernel)
theorem n591 : No 3 7 188012042305728 := fork 5 6 56477797845381648 0 n565 n590 (by decide +kernel)
theorem n592 : No 3 7 258380786483392 := fork 4 6 0 0 n566 n591 (by decide +kernel)
theorem n593 : No 3 7 12090214498496 := fork 4 5 54610993258505044 54611001312551764 c1 c1 (by decide +kernel)
theorem n594 : No 3 7 11815403700416 := fork 4 5 38953686949839648 54611259011634004 c284 c1 (by decide +kernel)
theorem n595 : No 3 7 12090281607360 := fork 3 5 0 0 n593 n594 (by decide +kernel)
theorem n596 : No 3 7 12090315161792 := fork 3 4 0 56972578078802448 n595 n595 (by decide +kernel)
theorem n597 : No 3 7 11952776069312 := fork 4 5 54613054842810964 54617572614611284 c174 c34 (by decide +kernel)
theorem n598 : No 3 7 11950662140096 := fork 4 5 54615245276254804 54611267064759124 c174 c174 (by decide +kernel)
theorem n599 : No 3 7 11952809623744 := fork 3 4 0 0 n597 n598 (by decide +kernel)
theorem n600 : No 3 7 11677998825664 := fork 4 5 56405642392716048 56405642392716048 n597 n593 (by decide +kernel)
theorem n601 : No 3 7 11952876732608 := fork 3 5 0 0 n599 n600 (by decide +kernel)
theorem n602 : No 3 7 12090315686080 := fork 2 5 0 0 n596 n601 (by decide +kernel)
theorem n603 : No 3 7 11943213318336 := fork 3 4 55912923746423568 56968454910133008 n598 n594 (by decide +kernel)
theorem n604 : No 3 7 11951803252928 := fork 4 5 0 56477797845381648 n603 n603 (by decide +kernel)
theorem n605 : No 3 7 12089242206400 := fork 2 5 56477797845381648 0 n601 n604 (by decide +kernel)
theorem n606 : No 3 7 12090315948224 := fork 2 4 0 0 n602 n605 (by decide +kernel)
theorem n607 : No 3 7 12090316079296 := fork 2 3 0 57003501843391248 n606 n606 (by decide +kernel)
theorem n608 : No 3 7 152827804434624 := fork 5 6 56411827146670608 0 n590 n607 (by decide +kernel)
theorem n609 : No 3 7 223196548612288 := fork 4 6 56972578078802448 0 n591 n608 (by decide +kernel)
theorem n610 : No 3 7 258380920701120 := fork 3 6 0 0 n592 n609 (by decide +kernel)
theorem n611 : No 3 7 275973106745536 := fork 2 6 0 0 n541 n610 (by decide +kernel)
theorem n612 : No 3 7 273696537235648 := fork 4 6 57005434578678048 39061404779950368 c59 c103 (by decide +kernel)
theorem n613 : No 3 7 238512299364544 := fork 4 6 29462797100605968 38962448716677408 c121 c133 (by decide +kernel)
theorem n614 : No 3 7 273696671453376 := fork 3 6 0 0 n612 n613 (by decide +kernel)
theorem n615 : No 3 7 273696705007808 := fork 3 4 0 56972578078802448 n614 n614 (by decide +kernel)
theorem n616 : No 3 7 256104352239808 := fork 4 6 56475736261075728 38921345862874128 c58 c183 (by decide +kernel)
theorem n617 : No 3 7 256102238310592 := fork 4 6 55912923746423568 37907046401987088 c58 c127 (by decide +kernel)
theorem n618 : No 3 7 256104385794240 := fork 3 4 0 0 n616 n617 (by decide +kernel)
theorem n619 : No 3 7 220902968053952 := fork 3 4 29462797100605968 29916345631204368 c127 c183 (by decide +kernel)
theorem n620 : No 3 7 150551403745472 := fork 3 4 3417997605606214 3418005658731334 c203 c203 (by decide +kernel)
theorem n621 : No 3 7 220920147923136 := fork 4 6 0 0 n619 n620 (by decide +kernel)
theorem n622 : No 3 7 256104520011968 := fork 3 6 0 0 n618 n621 (by decide +kernel)
theorem n623 : No 3 7 273696706056384 := fork 2 6 0 0 n615 n622 (by decide +kernel)
theorem n624 : No 3 7 273695463755968 := fork 4 6 56972578078802448 56477797845381648 c56 c57 (by decide +kernel)
theorem n625 : No 3 7 238511225884864 := fork 4 6 55912923746423568 29462797100605968 c57 c124 (by decide +kernel)
theorem n626 : No 3 7 273695597973696 := fork 3 6 0 0 n624 n625 (by decide +kernel)
theorem n627 : No 3 7 273693484044480 := fork 4 6 56968454910133008 56968454910133008 n612 n616 (by decide +kernel)
theorem n628 : No 3 7 273695631528128 := fork 3 4 0 0 n626 n627 (by decide +kernel)
theorem n629 : No 3 7 256086266663104 := fork 3 4 56968454910133008 56968454910133008 n625 n613 (by decide +kernel)
theorem n630 : No 3 7 185734568136896 := fork 3 4 37344233887507728 19892922770150928 c124 c127 (by decide +kernel)
theorem n631 : No 3 7 150550330265792 := fork 3 4 29354950437200928 3422386525503814 c345 c203 (by decide +kernel)
theorem n632 : No 3 7 185734702354624 := fork 3 6 0 0 n630 n631 (by decide +kernel)
theorem n633 : No 3 7 256103446532288 := fork 4 6 0 0 n629 n632 (by decide +kernel)
theorem n634 : No 3 7 273695632576704 := fork 2 6 0 0 n628 n633 (by decide +kernel)
theorem n635 : No 3 7 273696706318528 := fork 2 4 0 0 n623 n634 (by decide +kernel)
theorem n636 : No 3 7 273696706449600 := fork 2 3 0 57003501843391248 n635 n635 (by decide +kernel)
theorem n637 : No 3 7 273155371356352 := fork 4 6 39589170377011488 644780106196054 c77 c12 (by decide +kernel)
theorem n638 : No 3 7 273153257427136 := fork 4 6 56411698297651488 37939902917529888 c61 c110 (by decide +kernel)
theorem n639 : No 3 7 273155404910784 := fork 3 4 0 0 n637 n638 (by decide +kernel)
theorem n640 : No 3 7 237953987170496 := fork 3 4 39523199678300448 29495653616148768 c80 c109 (by decide +kernel)
theorem n641 : No 3 7 167602422862016 := fork 3 4 647228270056534 37906917552967968 c38 c141 (by decide +kernel)
theorem n642 : No 3 7 237971167039680 := fork 4 6 0 0 n640 n641 (by decide +kernel)
theorem n643 : No 3 7 273155539128512 := fork 3 6 0 0 n639 n642 (by decide +kernel)
theorem n644 : No 3 7 273154297876672 := fork 4 6 56372657043878928 39484158424527888 c65 c83 (by decide +kernel)
theorem n645 : No 3 7 237970060005568 := fork 4 6 55877876811322128 37799844000453648 c64 c199 (by decide +kernel)
theorem n646 : No 3 7 273154432094400 := fork 3 6 0 0 n644 n645 (by decide +kernel)
theorem n647 : No 3 7 273135138296000 := fork 3 6 55877876811322128 30584298994360848 c63 c72 (by decide +kernel)
theorem n648 : No 3 7 202783573987520 := fork 3 6 30545128890589968 29462797100605968 c81 c123 (by decide +kernel)
theorem n649 : No 3 7 273152318165184 := fork 4 6 0 0 n647 n648 (by decide +kernel)
theorem n650 : No 3 7 273154465648832 := fork 3 4 0 0 n646 n649 (by decide +kernel)
theorem n651 : No 3 7 273155539390656 := fork 2 4 0 0 n643 n650 (by decide +kernel)
theorem n652 : No 3 7 255563186360512 := fork 4 6 39484158424527888 785483285143894 c84 c55 (by decide +kernel)
theorem n653 : No 3 7 255561072431296 := fork 4 6 37933847012594448 37799844000453648 c112 c198 (by decide +kernel)
theorem n654 : No 3 7 255563219914944 := fork 3 4 0 0 n652 n653 (by decide +kernel)
theorem n655 : No 3 7 220361802174656 := fork 3 4 785354436121174 29462797100605968 c102 c126 (by decide +kernel)
theorem n656 : No 3 7 150010237866176 := fork 3 4 3424182359560774 3424182359560774 c25 c274 (by decide +kernel)
theorem n657 : No 3 7 220378982043840 := fork 4 6 0 0 n655 n656 (by decide +kernel)
theorem n658 : No 3 7 255563354132672 := fork 3 6 0 0 n654 n657 (by decide +kernel)
theorem n659 : No 3 7 255562112880832 := fork 4 6 39484158424527888 37272078419117328 c85 c201 (by decide +kernel)
theorem n660 : No 3 7 255559998951616 := fork 4 6 19923846549427728 37274140019148048 c104 c142 (by decide +kernel)
theorem n661 : No 3 7 255562146435264 := fork 3 4 0 0 n659 n660 (by decide +kernel)
theorem n662 : No 3 7 220360728694976 := fork 3 4 19857875835049488 785620187349334 c136 c128 (by decide +kernel)
theorem n663 : No 3 7 150009164386496 := fork 3 4 37271434157245728 3424190412685894 c344 c148 (by decide +kernel)
theorem n664 : No 3 7 220377908564160 := fork 4 6 0 0 n662 n663 (by decide +kernel)
theorem n665 : No 3 7 255562280652992 := fork 3 6 0 0 n661 n664 (by decide +kernel)
theorem n666 : No 3 7 255563354394816 := fork 2 4 0 0 n658 n665 (by decide +kernel)
theorem n667 : No 3 7 273155540439232 := fork 2 6 0 0 n651 n666 (by decide +kernel)
theorem n668 : No 3 7 273155540570304 := fork 2 3 0 57003501843391248 n667 n667 (by decide +kernel)
theorem n669 : No 3 7 273705296384192 := fork 4 5 0 0 n636 n668 (by decide +kernel)
theorem n670 : No 3 7 272880560558272 := fork 4 6 56405642392716048 2888170392785974 c60 c28 (by decide +kernel)
theorem n671 : No 3 7 272878446629056 := fork 4 6 55877876811322128 37933847012594448 c60 c108 (by decide +kernel)
theorem n672 : No 3 7 272880594112704 := fork 3 4 0 0 n670 n671 (by decide +kernel)
theorem n673 : No 3 7 237679176372416 := fork 3 4 29489597711213328 2888178445911094 c108 c28 (by decide +kernel)
theorem n674 : No 3 7 167327612063936 := fork 3 4 2888170392785974 2888178445911094 c4 c4 (by decide +kernel)
theorem n675 : No 3 7 237696356241600 := fork 4 6 0 0 n673 n674 (by decide +kernel)
theorem n676 : No 3 7 272880728330432 := fork 3 6 0 0 n672 n675 (by decide +kernel)
theorem n677 : No 3 7 272880728592576 := fork 2 4 0 55283625135129888 n676 n643 (by decide +kernel)
theorem n678 : No 3 7 272880720335040 := fork 2 4 55316610484024608 55316610484024608 n643 n615 (by decide +kernel)
theorem n679 : No 3 7 272880728723648 := fork 2 3 0 0 n677 n678 (by decide +kernel)
theorem n680 : No 3 7 255271229247680 := fork 3 4 39517143773365008 30545128890589968 c79 c79 (by decide +kernel)
theorem n681 : No 3 7 255270155768000 := fork 3 4 19857875835049488 30479158192858128 c131 c78 (by decide +kernel)
theorem n682 : No 3 7 255271229509824 := fork 2 4 0 0 n680 n681 (by decide +kernel)
theorem n683 : No 3 7 255271187697856 := fork 2 4 39484158424527888 21540128659093008 c78 c74 (by decide +kernel)
theorem n684 : No 3 7 255269073768640 := fork 2 4 20385641416443408 21507143310198288 c131 c74 (by decide +kernel)
theorem n685 : No 3 7 255271221252288 := fork 3 4 0 0 n683 n684 (by decide +kernel)
theorem n686 : No 3 7 255271229640896 := fork 2 3 0 0 n682 n685 (by decide +kernel)
theorem n687 : No 3 7 184919664939200 := fork 3 4 2863431397937734 37801905600484368 c22 c138 (by decide +kernel)
theorem n688 : No 3 7 184918591459520 := fork 3 4 37274140019148048 28302125136373008 c135 c132 (by decide +kernel)
theorem n689 : No 3 7 184919665201344 := fork 2 4 0 0 n687 n688 (by decide +kernel)
theorem n690 : No 3 7 184919623389376 := fork 2 4 2863560246960454 20385641416443408 c14 c129 (by decide +kernel)
theorem n691 : No 3 7 184917509460160 := fork 2 4 37801905600484368 752514026774614 c139 c109 (by decide +kernel)
theorem n692 : No 3 7 184919656943808 := fork 3 4 0 0 n690 n691 (by decide +kernel)
theorem n693 : No 3 7 184919665332416 := fork 2 3 0 0 n689 n692 (by decide +kernel)
theorem n694 : No 3 7 255288409510080 := fork 4 6 0 0 n686 n693 (by decide +kernel)
theorem n695 : No 3 7 149735427068096 := fork 3 4 3424182359560774 3424190412685894 c10 c10 (by decide +kernel)
theorem n696 : No 3 7 149734353588416 := fork 3 4 3424182359560774 3424448110788934 c175 c21 (by decide +kernel)
theorem n697 : No 3 7 149735427330240 := fork 2 4 0 0 n695 n696 (by decide +kernel)
theorem n698 : No 3 7 149734345330880 := fork 3 4 3424327314776134 3424456163856454 c120 c120 (by decide +kernel)
theorem n699 : No 3 7 149735419072704 := fork 2 4 56972578078802448 0 n696 n698 (by decide +kernel)
theorem n700 : No 3 7 149735427461312 := fork 2 3 0 0 n697 n699 (by decide +kernel)
theorem n701 : No 3 7 220104171638976 := fork 4 6 56972578078802448 0 n693 n700 (by decide +kernel)
theorem n702 : No 3 7 255288543727808 := fork 3 6 0 0 n694 n701 (by decide +kernel)
theorem n703 : No 3 7 272880729772224 := fork 2 6 0 0 n679 n702 (by decide +kernel)
theorem n704 : No 3 7 273430485586112 := fork 4 5 56972578078802448 0 n668 n703 (by decide +kernel)
theorem n705 : No 3 7 273705363493056 := fork 3 5 0 0 n669 n704 (by decide +kernel)
theorem n706 : No 3 7 273293047156928 := fork 4 5 56968454910133008 56405126995591968 n703 n458 (by decide +kernel)
theorem n707 : No 3 7 273567925063872 := fork 3 5 57003501843391248 0 n704 n706 (by decide +kernel)
theorem n708 : No 3 7 273705364017344 := fork 2 5 0 0 n705 n707 (by decide +kernel)
theorem n709 : No 3 7 135012043772096 := fork 4 5 39587237641724688 39484158424527888 c73 c82 (by decide +kernel)
theorem n710 : No 3 7 135009929842880 := fork 4 5 30580175825691408 37933847012594448 c73 c105 (by decide +kernel)
theorem n711 : No 3 7 135012077326528 := fork 3 4 0 0 n709 n710 (by decide +kernel)
theorem n712 : No 3 7 134728676593856 := fork 3 4 29489597711213328 30479158192858128 c105 c82 (by decide +kernel)
theorem n713 : No 3 7 134187510714560 := fork 3 4 39517143773365008 30545128890589968 c75 c75 (by decide +kernel)
theorem n714 : No 3 7 134737266528448 := fork 4 5 0 0 n712 n713 (by decide +kernel)
theorem n715 : No 3 7 135012144435392 := fork 3 5 0 0 n711 n714 (by decide +kernel)
theorem n716 : No 3 7 135149583388864 := fork 2 5 54754184517661008 0 n686 n715 (by decide +kernel)
theorem n717 : No 3 7 135148408721600 := fork 4 5 48528328761754128 39587237641724688 c69 c71 (by decide +kernel)
theorem n718 : No 3 7 134873597923520 := fork 4 5 30584298994360848 55877876811322128 c71 c62 (by decide +kernel)
theorem n719 : No 3 7 135148475830464 := fork 3 5 0 0 n717 n718 (by decide +kernel)
theorem n720 : No 3 7 135146361901248 := fork 4 5 54716818301993808 56968454910133008 n683 n709 (by decide +kernel)
theorem n721 : No 3 7 135148509384896 := fork 3 4 0 0 n719 n720 (by decide +kernel)
theorem n722 : No 3 7 135000333537472 := fork 3 5 46280815291745568 30480833231021088 c131 c79 (by decide +kernel)
theorem n723 : No 3 7 135002481021120 := fork 3 4 56968454910133008 0 n718 n722 (by decide +kernel)
theorem n724 : No 3 7 134461248032960 := fork 3 4 56372657043878928 19923846549427728 c62 c105 (by decide +kernel)
theorem n725 : No 3 7 134186437234880 := fork 3 4 29357656299103248 30479158192858128 c149 c75 (by decide +kernel)
theorem n726 : No 3 7 134461315141824 := fork 3 5 0 0 n724 n725 (by decide +kernel)
theorem n727 : No 3 7 135011070955712 := fork 4 5 0 0 n723 n726 (by decide +kernel)
theorem n728 : No 3 7 135148509909184 := fork 2 5 0 0 n721 n727 (by decide +kernel)
theorem n729 : No 3 7 135149583651008 := fork 2 4 0 0 n716 n728 (by decide +kernel)
theorem n730 : No 3 7 135149583782080 := fork 2 3 0 57003501843391248 n729 n729 (by decide +kernel)
theorem n731 : No 3 7 64796844413120 := fork 4 5 780965513343574 38921345862874128 c83 c184 (by decide +kernel)
theorem n732 : No 3 7 64522033615040 := fork 4 5 29462797100605968 779169682166614 c122 c123 (by decide +kernel)
theorem n733 : No 3 7 64796911521984 := fork 3 5 0 0 n731 n732 (by decide +kernel)
theorem n734 : No 3 7 64786207658176 := fork 3 5 779032778117974 30056533397299728 c72 c97 (by decide +kernel)
theorem n735 : No 3 7 64245041778880 := fork 3 5 37898800048001808 29495782465167888 c189 c101 (by decide +kernel)
theorem n736 : No 3 7 64794797592768 := fork 4 5 0 0 n734 n735 (by decide +kernel)
theorem n737 : No 3 7 64796945076416 := fork 3 4 0 0 n733 n736 (by decide +kernel)
theorem n738 : No 3 7 64798018818240 := fork 2 4 54754184517661008 0 n693 n737 (by decide +kernel)
theorem n739 : No 3 7 64660479463616 := fork 4 5 38921345862874128 780973567390294 c186 c47 (by decide +kernel)
theorem n740 : No 3 7 64658365534400 := fork 4 5 778903929037654 37898800048001808 c153 c192 (by decide +kernel)
theorem n741 : No 3 7 64660513018048 := fork 3 4 0 0 n739 n740 (by decide +kernel)
theorem n742 : No 3 7 64377112285376 := fork 3 4 37898800048001808 29495782465167888 c191 c102 (by decide +kernel)
theorem n743 : No 3 7 63835946406080 := fork 3 4 752369071559254 29357656299103248 c24 c145 (by decide +kernel)
theorem n744 : No 3 7 64385702219968 := fork 4 5 0 0 n742 n743 (by decide +kernel)
theorem n745 : No 3 7 64660580126912 := fork 3 5 0 0 n741 n744 (by decide +kernel)
theorem n746 : No 3 7 64659405983936 := fork 4 5 20449550515123728 37338049117828368 c188 c190 (by decide +kernel)
theorem n747 : No 3 7 64657292054720 := fork 4 5 19892922770150928 37274140019148048 c125 c152 (by decide +kernel)
theorem n748 : No 3 7 64659439538368 := fork 3 4 0 0 n746 n747 (by decide +kernel)
theorem n749 : No 3 7 64376038805696 := fork 3 4 37274140019148048 785620187349334 c150 c99 (by decide +kernel)
theorem n750 : No 3 7 63834872926400 := fork 3 4 37274140019148048 29357656299103248 c148 c146 (by decide +kernel)
theorem n751 : No 3 7 64384628740288 := fork 4 5 0 0 n749 n750 (by decide +kernel)
theorem n752 : No 3 7 64659506647232 := fork 3 5 0 0 n748 n751 (by decide +kernel)
theorem n753 : No 3 7 64660580389056 := fork 2 4 0 0 n745 n752 (by decide +kernel)
theorem n754 : No 3 7 64798019342528 := fork 2 5 0 0 n738 n753 (by decide +kernel)
theorem n755 : No 3 7 64798019473600 := fork 2 3 0 57003501843391248 n754 n754 (by decide +kernel)
theorem n756 : No 3 7 135166763651264 := fork 4 6 0 0 n730 n755 (by decide +kernel)
theorem n757 : No 3 7 29604083716288 := fork 3 5 3417860701557574 29453906484749088 c110 c335 (by decide +kernel)
theorem n758 : No 3 7 29601969787072 := fork 3 5 3417876808729414 3417876808729414 c260 c19 (by decide +kernel)
theorem n759 : No 3 7 29604117270720 := fork 3 4 0 0 n757 n758 (by decide +kernel)
theorem n760 : No 3 7 29062884282560 := fork 3 4 3417997605606214 3417876808729414 c139 c319 (by decide +kernel)
theorem n761 : No 3 7 28788073484480 := fork 3 4 3418005658731334 3418005658731334 c272 c23 (by decide +kernel)
theorem n762 : No 3 7 29062951391424 := fork 3 5 0 0 n760 n761 (by decide +kernel)
theorem n763 : No 3 7 29612707205312 := fork 4 5 0 0 n759 n762 (by decide +kernel)
theorem n764 : No 3 7 29613780947136 := fork 2 4 54754184517661008 0 n700 n763 (by decide +kernel)
theorem n765 : No 3 7 29612598284480 := fork 4 5 3419793436783174 37338049117828368 c103 c187 (by decide +kernel)
theorem n766 : No 3 7 29337787486400 := fork 4 5 29354950437200928 37272078419117328 c322 c196 (by decide +kernel)
theorem n767 : No 3 7 29612665393344 := fork 3 5 0 0 n765 n766 (by decide +kernel)
theorem n768 : No 3 7 29612698947776 := fork 3 4 0 56972578078802448 n767 n767 (by decide +kernel)
theorem n769 : No 3 7 29613772689600 := fork 2 4 56972578078802448 0 n763 n768 (by decide +kernel)
theorem n770 : No 3 7 29613781078208 := fork 2 3 0 0 n764 n769 (by decide +kernel)
theorem n771 : No 3 7 29467685212352 := fork 3 4 3417739906523974 3417876808729414 c279 c279 (by decide +kernel)
theorem n772 : No 3 7 29466611732672 := fork 3 4 19855169973147168 29915701369332768 c298 c312 (by decide +kernel)
theorem n773 : No 3 7 29467685474496 := fork 2 4 0 0 n771 n772 (by decide +kernel)
theorem n774 : No 3 7 29467643662528 := fork 2 4 38920701601002528 3420204145127494 c312 c78 (by decide +kernel)
theorem n775 : No 3 7 29465529733312 := fork 2 4 20382935554541088 3422394578571334 c298 c78 (by decide +kernel)
theorem n776 : No 3 7 29467677216960 := fork 3 4 0 0 n774 n775 (by decide +kernel)
theorem n777 : No 3 7 29467685605568 := fork 2 3 0 0 n773 n776 (by decide +kernel)
theorem n778 : No 3 7 28926519333056 := fork 3 4 3417997605606214 3417997605606214 c42 c295 (by decide +kernel)
theorem n779 : No 3 7 28925445853376 := fork 3 4 37272078419117328 3424190412685894 c197 c135 (by decide +kernel)
theorem n780 : No 3 7 28926519595200 := fork 2 4 0 0 n778 n779 (by decide +kernel)
theorem n781 : No 3 7 28926477783232 := fork 2 4 3424311208583494 3420188038934854 c18 c254 (by decide +kernel)
theorem n782 : No 3 7 28924363854016 := fork 2 4 37799199738582048 3424327314776134 c319 c80 (by decide +kernel)
theorem n783 : No 3 7 28926511337664 := fork 3 4 0 0 n781 n782 (by decide +kernel)
theorem n784 : No 3 7 28926519726272 := fork 2 3 0 0 n780 n783 (by decide +kernel)
theorem n785 : No 3 7 29476275540160 := fork 4 5 0 0 n777 n784 (by decide +kernel)
theorem n786 : No 3 7 28651708534976 := fork 3 4 3424182359560774 3424190412685894 c5 c5 (by decide +kernel)
theorem n787 : No 3 7 28650635055296 := fork 3 4 29357656299103248 3424190412685894 c144 c30 (by decide +kernel)
theorem n788 : No 3 7 28651708797120 := fork 2 4 0 0 n786 n787 (by decide +kernel)
theorem n789 : No 3 7 28650626797760 := fork 3 4 20385641416443408 19857875835049488 c143 c143 (by decide +kernel)
theorem n790 : No 3 7 28651700539584 := fork 2 4 56972578078802448 0 n787 n789 (by decide +kernel)
theorem n791 : No 3 7 28651708928192 := fork 2 3 0 0 n788 n790 (by decide +kernel)
theorem n792 : No 3 7 29201464742080 := fork 4 5 56972578078802448 0 n784 n791 (by decide +kernel)
theorem n793 : No 3 7 29476342649024 := fork 3 5 0 0 n785 n792 (by decide +kernel)
theorem n794 : No 3 7 29613781602496 := fork 2 5 0 0 n770 n793 (by decide +kernel)
theorem n795 : No 3 7 99982525780160 := fork 4 6 56972578078802448 0 n755 n794 (by decide +kernel)
theorem n796 : No 3 7 135166897868992 := fork 3 6 0 0 n756 n795 (by decide +kernel)
theorem n797 : No 3 7 82390340784320 := fork 4 6 56968454910133008 11375825403593313 n794 n590 (by decide +kernel)
theorem n798 : No 3 7 117574712873152 := fork 3 6 57003501843391248 0 n795 n797 (by decide +kernel)
theorem n799 : No 3 7 135166898917568 := fork 2 6 0 0 n796 n798 (by decide +kernel)
theorem n800 : No 3 7 275904387272896 := fork 5 6 0 0 n708 n799 (by decide +kernel)
theorem n801 : No 3 7 275973106749632 := fork 1 5 0 0 n611 n800 (by decide +kernel)
theorem n802 : No 3 7 258285658757312 := fork 5 6 48453725179683648 45814897256244048 c90 c114 (by decide +kernel)
theorem n803 : No 3 7 258010847959232 := fork 5 6 30551184795525408 46798015220044848 c86 c350 (by decide +kernel)
theorem n804 : No 3 7 258285725866176 := fork 3 5 0 0 n802 n803 (by decide +kernel)
theorem n805 : No 3 7 220902464739520 := fork 3 5 29915701369332768 29452360313299248 c352 c212 (by decide +kernel)
theorem n806 : No 3 7 82363999639744 := fork 3 5 3523001501094694 3450862157562934 c192 c198 (by decide +kernel)
theorem n807 : No 3 7 223101487995072 := fork 5 6 0 0 n805 n806 (by decide +kernel)
theorem n808 : No 3 7 258285860083904 := fork 3 6 0 0 n804 n807 (by decide +kernel)
theorem n809 : No 3 7 275878046128320 := fork 2 6 54723260754051408 0 n650 n808 (by decide +kernel)
theorem n810 : No 3 7 275740405323968 := fork 5 6 55811906113590288 48486710528517168 c66 c87 (by decide +kernel)
theorem n811 : No 3 7 240556167452864 := fork 5 6 30584170145341728 3450846050391094 c87 c170 (by decide +kernel)
theorem n812 : No 3 7 275740539541696 := fork 3 6 0 0 n810 n811 (by decide +kernel)
theorem n813 : No 3 7 275465728743616 := fork 5 6 56337094713619008 55805334813496368 n647 n802 (by decide +kernel)
theorem n814 : No 3 7 275740606650560 := fork 3 5 0 0 n812 n813 (by decide +kernel)
theorem n815 : No 3 7 255949331290304 := fork 3 6 21540128659093008 3424448110788934 c87 c247 (by decide +kernel)
theorem n816 : No 3 7 255674520492224 := fork 3 6 19917146399331888 3034808663081254 c104 c128 (by decide +kernel)
theorem n817 : No 3 7 255949398399168 := fork 3 5 0 0 n815 n816 (by decide +kernel)
theorem n818 : No 3 7 117410799081664 := fork 3 5 3525216094662694 19888155322963488 c170 c353 (by decide +kernel)
theorem n819 : No 3 7 82226561210560 := fork 3 5 19881970569991728 3424448110788934 c333 c210 (by decide +kernel)
theorem n820 : No 3 7 117410933299392 := fork 3 6 0 0 n818 n819 (by decide +kernel)
theorem n821 : No 3 7 258148421654720 := fork 5 6 0 0 n817 n820 (by decide +kernel)
theorem n822 : No 3 7 275740607699136 := fork 2 6 0 0 n814 n821 (by decide +kernel)
theorem n823 : No 3 7 275878046652608 := fork 2 5 0 0 n809 n822 (by decide +kernel)
theorem n824 : No 3 7 275878046783680 := fork 2 3 0 57003501843391248 n823 n823 (by decide +kernel)
theorem n825 : No 3 7 275875931281600 := fork 2 3 54723260754051408 55351786269127968 n643 n650 (by decide +kernel)
theorem n826 : No 3 7 256084655790272 := fork 3 6 55910475614999088 29909774331110448 c62 c190 (by decide +kernel)
theorem n827 : No 3 7 255809844992192 := fork 3 6 30577727694266928 2465811392692534 c82 c47 (by decide +kernel)
theorem n828 : No 3 7 256084722899136 := fork 3 5 0 0 n826 n827 (by decide +kernel)
theorem n829 : No 3 7 117546123581632 := fork 3 5 2465408737415734 30052023681508128 c123 c101 (by decide +kernel)
theorem n830 : No 3 7 117546257799360 := fork 3 6 0 55351786269127968 n829 n761 (by decide +kernel)
theorem n831 : No 3 7 258283746154688 := fork 5 6 0 0 n828 n830 (by decide +kernel)
theorem n832 : No 3 7 258283536570560 := fork 5 6 48486710528517168 46204536655787328 c71 c184 (by decide +kernel)
theorem n833 : No 3 7 258008725772480 := fork 5 6 30480833231021088 46798272934794288 c73 c189 (by decide +kernel)
theorem n834 : No 3 7 258283603679424 := fork 3 5 0 0 n832 n833 (by decide +kernel)
theorem n835 : No 3 7 220900342552768 := fork 3 5 46798272934794288 28326477586064688 c188 c186 (by decide +kernel)
theorem n836 : No 3 7 223099365808320 := fork 5 6 0 55351786269127968 n835 n760 (by decide +kernel)
theorem n837 : No 3 7 258283737897152 := fork 3 6 0 0 n834 n836 (by decide +kernel)
theorem n838 : No 3 7 258283746285760 := fork 2 3 0 0 n831 n837 (by decide +kernel)
theorem n839 : No 3 7 275875932330176 := fork 2 6 0 0 n825 n838 (by decide +kernel)
theorem n840 : No 3 7 273539403405504 := fork 2 6 55277569232160048 55875299829895728 n644 n832 (by decide +kernel)
theorem n841 : No 3 7 273539260930240 := fork 2 6 55285815570416928 21508818348361248 c56 c69 (by decide +kernel)
theorem n842 : No 3 7 238355023059136 := fork 2 6 55805334813496368 2465819445760054 c57 c83 (by decide +kernel)
theorem n843 : No 3 7 273539395147968 := fork 3 6 0 0 n841 n842 (by decide +kernel)
theorem n844 : No 3 7 273539403536576 := fork 2 3 0 0 n840 n843 (by decide +kernel)
theorem n845 : No 3 7 273264591689920 := fork 2 3 55277569232160048 55277569232160048 n637 n612 (by decide +kernel)
theorem n846 : No 3 7 255672406694080 := fork 3 6 56403065411289648 56403065411289648 n683 n690 (by decide +kernel)
theorem n847 : No 3 7 273264592738496 := fork 2 6 0 0 n845 n846 (by decide +kernel)
theorem n848 : No 3 7 273539470645440 := fork 3 5 0 0 n844 n847 (by decide +kernel)
theorem n849 : No 3 7 135000928999616 := fork 3 6 56935083014173728 29920082269398048 c57 c124 (by decide +kernel)
theorem n850 : No 3 7 135000937388224 := fork 2 3 55277569232160048 0 n659 n849 (by decide +kernel)
theorem n851 : No 3 7 117408618174656 := fork 2 3 29920082269398048 2469684915286054 c122 c83 (by decide +kernel)
theorem n852 : No 3 7 117408752392384 := fork 3 6 0 55351786269127968 n851 n757 (by decide +kernel)
theorem n853 : No 3 7 135000938436800 := fork 2 6 0 0 n850 n852 (by decide +kernel)
theorem n854 : No 3 7 134726126590144 := fork 2 3 55277569232160048 55277569232160048 n652 n616 (by decide +kernel)
theorem n855 : No 3 7 117133941594304 := fork 3 6 55351786269127968 55351786269127968 n734 n758 (by decide +kernel)
theorem n856 : No 3 7 134726127638720 := fork 2 6 0 0 n854 n855 (by decide +kernel)
theorem n857 : No 3 7 135001005545664 := fork 3 5 0 0 n853 n856 (by decide +kernel)
theorem n858 : No 3 7 275738493900992 := fork 5 6 0 0 n848 n857 (by decide +kernel)
theorem n859 : No 3 7 275875932854464 := fork 2 5 0 0 n839 n858 (by decide +kernel)
theorem n860 : No 3 7 275878080338112 := fork 3 4 0 0 n824 n859 (by decide +kernel)
theorem n861 : No 3 7 275877006858432 := fork 3 4 57003501843391248 56968068363010848 n859 n491 (by decide +kernel)
theorem n862 : No 3 7 275878080600256 := fork 2 4 0 0 n860 n861 (by decide +kernel)
theorem n863 : No 3 7 203189951977664 := fork 3 6 39452976962998848 3450982954439734 c87 c247 (by decide +kernel)
theorem n864 : No 3 7 202915141179584 := fork 3 6 30542551909163568 29313847614858048 c73 c186 (by decide +kernel)
theorem n865 : No 3 7 203190019086528 := fork 3 5 0 0 n863 n864 (by decide +kernel)
theorem n866 : No 3 7 64651419769024 := fork 3 5 3487825718756134 3450982954439734 c247 c239 (by decide +kernel)
theorem n867 : No 3 7 29467181897920 := fork 3 5 29453906484749088 29451844900446768 c336 c349 (by decide +kernel)
theorem n868 : No 3 7 64651553986752 := fork 3 6 0 0 n866 n867 (by decide +kernel)
theorem n869 : No 3 7 205389042342080 := fork 5 6 0 0 n865 n868 (by decide +kernel)
theorem n870 : No 3 7 205526481295552 := fork 2 5 54723260754051408 0 n665 n869 (by decide +kernel)
theorem n871 : No 3 7 205388832757952 := fork 5 6 21543994130699808 38927272934511648 c85 c136 (by decide +kernel)
theorem n872 : No 3 7 170204594886848 := fork 5 6 3424311208583494 38920701601002528 c163 c313 (by decide +kernel)
theorem n873 : No 3 7 205388966975680 := fork 3 6 0 0 n871 n872 (by decide +kernel)
theorem n874 : No 3 7 202915132922048 := fork 3 6 21535490093360688 3028358158881334 c73 c153 (by decide +kernel)
theorem n875 : No 3 7 64376667822272 := fork 3 6 3486158736605494 37799199738582048 c239 c323 (by decide +kernel)
theorem n876 : No 3 7 205114156177600 := fork 5 6 0 0 n874 n875 (by decide +kernel)
theorem n877 : No 3 7 205389034084544 := fork 3 5 0 0 n873 n876 (by decide +kernel)
theorem n878 : No 3 7 205526473038016 := fork 2 5 55778791916720448 0 n821 n877 (by decide +kernel)
theorem n879 : No 3 7 205526481426624 := fork 2 3 0 0 n870 n878 (by decide +kernel)
theorem n880 : No 3 7 185735063460032 := fork 2 5 20455477586761248 20445169648473648 c142 c201 (by decide +kernel)
theorem n881 : No 3 7 185735071848640 := fork 2 3 55215850553218368 0 n818 n880 (by decide +kernel)
theorem n882 : No 3 7 185460260526272 := fork 2 3 3424182359560774 3486158736605494 c163 c247 (by decide +kernel)
theorem n883 : No 3 7 185322822097088 := fork 2 3 3028487007904054 20308847383361088 c153 c186 (by decide +kernel)
theorem n884 : No 3 7 185460261050560 := fork 2 5 0 0 n882 n883 (by decide +kernel)
theorem n885 : No 3 7 185735138957504 := fork 3 5 0 0 n881 n884 (by decide +kernel)
theorem n886 : No 3 7 47196673202368 := fork 3 5 3487825718756134 38953686949839648 c210 c313 (by decide +kernel)
theorem n887 : No 3 7 47059234773184 := fork 3 5 38920701601002528 37271434157245728 c333 c323 (by decide +kernel)
theorem n888 : No 3 7 47196673726656 := fork 2 5 0 0 n886 n887 (by decide +kernel)
theorem n889 : No 3 7 47196665469120 := fork 3 5 54688084971885648 57003501843391248 n663 n867 (by decide +kernel)
theorem n890 : No 3 7 47196673857728 := fork 2 3 0 0 n888 n889 (by decide +kernel)
theorem n891 : No 3 7 187934162213056 := fork 5 6 0 0 n885 n890 (by decide +kernel)
theorem n892 : No 3 7 150550900431040 := fork 3 5 29453906484749088 29354950437200928 c314 c347 (by decide +kernel)
theorem n893 : No 3 7 150550892173504 := fork 3 5 20448906253252128 28291172936213808 c314 c336 (by decide +kernel)
theorem n894 : No 3 7 150550900562112 := fork 2 3 0 0 n892 n893 (by decide +kernel)
theorem n895 : No 3 7 150413395024064 := fork 2 3 19846923634890288 20382935554541088 c336 c347 (by decide +kernel)
theorem n896 : No 3 7 150413462132928 := fork 3 5 0 56405126995591968 n895 n771 (by decide +kernel)
theorem n897 : No 3 7 150550901086400 := fork 2 5 0 0 n894 n896 (by decide +kernel)
theorem n898 : No 3 7 152749924341952 := fork 5 6 0 10881045172015713 n897 n561 (by decide +kernel)
theorem n899 : No 3 7 187934296430784 := fork 3 6 0 0 n891 n898 (by decide +kernel)
theorem n900 : No 3 7 205526482475200 := fork 2 6 0 0 n879 n899 (by decide +kernel)
theorem n901 : No 3 7 205524366973120 := fork 2 3 54723260754051408 55778791916720448 n658 n808 (by decide +kernel)
theorem n902 : No 3 7 203187838048448 := fork 3 6 30577727694266928 29876788982276928 c86 c212 (by decide +kernel)
theorem n903 : No 3 7 203187905157312 := fork 3 5 0 54789231452762448 n902 n827 (by decide +kernel)
theorem n904 : No 3 7 64649305839808 := fork 3 5 3450846050391094 30584170145341728 c163 c88 (by decide +kernel)
theorem n905 : No 3 7 29465067968704 := fork 3 5 29979610482762288 3418005658731334 c347 c50 (by decide +kernel)
theorem n906 : No 3 7 64649440057536 := fork 3 6 0 0 n904 n905 (by decide +kernel)
theorem n907 : No 3 7 205386928412864 := fork 5 6 0 0 n903 n906 (by decide +kernel)
theorem n908 : No 3 7 203187829790912 := fork 3 6 21540128659093008 28299419274470688 c89 c355 (by decide +kernel)
theorem n909 : No 3 7 202913018992832 := fork 3 6 28361395700655408 28291301800961328 c105 c192 (by decide +kernel)
theorem n910 : No 3 7 203187896899776 := fork 3 5 0 0 n908 n909 (by decide +kernel)
theorem n911 : No 3 7 64649297582272 := fork 3 5 46305296571966768 3424456163856454 c355 c220 (by decide +kernel)
theorem n912 : No 3 7 29465059711168 := fork 3 5 29915701369332768 28299419274470688 c327 c307 (by decide +kernel)
theorem n913 : No 3 7 64649431800000 := fork 3 6 0 0 n911 n912 (by decide +kernel)
theorem n914 : No 3 7 205386920155328 := fork 5 6 0 0 n910 n913 (by decide +kernel)
theorem n915 : No 3 7 205386928543936 := fork 2 3 0 0 n907 n914 (by decide +kernel)
theorem n916 : No 3 7 205524367497408 := fork 2 5 0 0 n901 n915 (by decide +kernel)
theorem n917 : No 3 7 185733024372928 := fork 3 5 29915701369332768 30545128890589968 c308 c88 (by decide +kernel)
theorem n918 : No 3 7 185733016115392 := fork 3 5 20972548666959408 3424456163856454 c356 c239 (by decide +kernel)
theorem n919 : No 3 7 185733024504000 := fork 2 3 0 0 n917 n918 (by decide +kernel)
theorem n920 : No 3 7 185595518965952 := fork 2 3 19855169973147168 20382935554541088 c356 c358 (by decide +kernel)
theorem n921 : No 3 7 185595586074816 := fork 3 5 0 56372141646754848 n920 n742 (by decide +kernel)
theorem n922 : No 3 7 185733025028288 := fork 2 5 0 0 n919 n921 (by decide +kernel)
theorem n923 : No 3 7 150548786501824 := fork 3 5 29915701369332768 3556389507170614 c305 c50 (by decide +kernel)
theorem n924 : No 3 7 150548778244288 := fork 3 5 28332404624287008 28299419274470688 c328 c349 (by decide +kernel)
theorem n925 : No 3 7 150548786632896 := fork 2 3 0 0 n923 n924 (by decide +kernel)
theorem n926 : No 3 7 150411281094848 := fork 2 3 3521342572069174 3424456163856454 c190 c201 (by decide +kernel)
theorem n927 : No 3 7 150411348203712 := fork 3 5 0 56405126995591968 n926 n778 (by decide +kernel)
theorem n928 : No 3 7 150548787157184 := fork 2 5 0 0 n925 n927 (by decide +kernel)
theorem n929 : No 3 7 185733159246016 := fork 3 6 0 0 n922 n928 (by decide +kernel)
theorem n930 : No 3 7 47194559273152 := fork 3 5 3523001501094694 3523017608266534 c183 c82 (by decide +kernel)
theorem n931 : No 3 7 47057120843968 := fork 3 5 46276434391680288 3424448110788934 c324 c84 (by decide +kernel)
theorem n932 : No 3 7 47194559797440 := fork 2 5 0 0 n930 n931 (by decide +kernel)
theorem n933 : No 3 7 46919673632960 := fork 2 5 3520956023964214 3424456163856454 c221 c186 (by decide +kernel)
theorem n934 : No 3 7 47194551539904 := fork 3 5 54758178838286928 0 n926 n933 (by decide +kernel)
theorem n935 : No 3 7 47194559928512 := fork 2 3 0 0 n932 n934 (by decide +kernel)
theorem n936 : No 3 7 47194694146240 := fork 3 6 0 10250200374461793 n935 n480 (by decide +kernel)
theorem n937 : No 3 7 187932182501568 := fork 5 6 0 0 n929 n936 (by decide +kernel)
theorem n938 : No 3 7 205524368545984 := fork 2 6 0 0 n916 n937 (by decide +kernel)
theorem n939 : No 3 7 205526516029632 := fork 3 4 0 0 n900 n938 (by decide +kernel)
theorem n940 : No 3 7 203324202997952 := fork 3 6 30052023681508128 29876788982276928 c98 c210 (by decide +kernel)
theorem n941 : No 3 7 203324194740416 := fork 3 6 21047023450011168 28326477586064688 c98 c211 (by decide +kernel)
theorem n942 : No 3 7 203324203129024 := fork 2 3 0 0 n940 n941 (by decide +kernel)
theorem n943 : No 3 7 185731883915456 := fork 2 3 19882228284741168 20871788750779968 c211 c210 (by decide +kernel)
theorem n944 : No 3 7 150547646044352 := fork 2 3 29909774331110448 20937759448450608 c206 c206 (by decide +kernel)
theorem n945 : No 3 7 185732018133184 := fork 3 6 0 0 n943 n944 (by decide +kernel)
theorem n946 : No 3 7 203324204177600 := fork 2 6 0 0 n942 n945 (by decide +kernel)
theorem n947 : No 3 7 203049392199872 := fork 3 6 30480833231021088 2474186579968534 c70 c51 (by decide +kernel)
theorem n948 : No 3 7 203049392330944 := fork 2 3 0 55316610484024608 n947 n940 (by decide +kernel)
theorem n949 : No 3 7 185457073117376 := fork 2 3 28369770888914208 19892536223028768 c99 c128 (by decide +kernel)
theorem n950 : No 3 7 150272835246272 := fork 2 3 3521342572069174 3529588910326054 c39 c270 (by decide +kernel)
theorem n951 : No 3 7 185457207335104 := fork 3 6 0 0 n949 n950 (by decide +kernel)
theorem n952 : No 3 7 203049393379520 := fork 2 6 0 0 n948 n951 (by decide +kernel)
theorem n953 : No 3 7 203324271286464 := fork 3 5 0 0 n946 n952 (by decide +kernel)
theorem n954 : No 3 7 202911953901760 := fork 3 6 56405126995591968 56405126995591968 n713 n743 (by decide +kernel)
theorem n955 : No 3 7 185319768905920 := fork 3 6 56372141646754848 56405126995591968 n743 n786 (by decide +kernel)
theorem n956 : No 3 7 202911954950336 := fork 2 6 0 0 n954 n955 (by decide +kernel)
theorem n957 : No 3 7 203186832857280 := fork 3 5 57003501843391248 0 n952 n956 (by decide +kernel)
theorem n958 : No 3 7 203324271810752 := fork 2 5 0 0 n953 n957 (by decide +kernel)
theorem n959 : No 3 7 64648232360128 := fork 3 5 19882228284741168 28369770888914208 c208 c100 (by decide +kernel)
theorem n960 : No 3 7 64785671313600 := fork 2 5 54754184517661008 0 n949 n959 (by decide +kernel)
theorem n961 : No 3 7 64785671444672 := fork 2 3 0 57003501843391248 n960 n960 (by decide +kernel)
theorem n962 : No 3 7 29601424660672 := fork 3 5 3520939916792374 3520956023964214 c133 c196 (by decide +kernel)
theorem n963 : No 3 7 29601433049280 := fork 2 3 54754184517661008 0 n950 n962 (by decide +kernel)
theorem n964 : No 3 7 29463927511232 := fork 2 3 29909516616361008 3521350625136694 c279 c79 (by decide +kernel)
theorem n965 : No 3 7 29189116713152 := fork 2 3 3521342572069174 3521342572069174 c15 c256 (by decide +kernel)
theorem n966 : No 3 7 29463994620096 := fork 3 5 0 0 n964 n965 (by decide +kernel)
theorem n967 : No 3 7 29601433573568 := fork 2 5 0 0 n963 n966 (by decide +kernel)
theorem n968 : No 3 7 64785805662400 := fork 3 6 0 0 n961 n967 (by decide +kernel)
theorem n969 : No 3 7 47193620666560 := fork 3 6 57003501843391248 10876922003346273 n967 n450 (by decide +kernel)
theorem n970 : No 3 7 64785806710976 := fork 2 6 0 0 n968 n969 (by decide +kernel)
theorem n971 : No 3 7 205523295066304 := fork 5 6 0 0 n958 n970 (by decide +kernel)
theorem n972 : No 3 7 205525442549952 := fork 3 4 57003501843391248 0 n938 n971 (by decide +kernel)
theorem n973 : No 3 7 205526516291776 := fork 2 4 0 0 n939 n972 (by decide +kernel)
theorem n974 : No 3 7 275895260469440 := fork 4 6 0 0 n862 n973 (by decide +kernel)
theorem n975 : No 3 7 275903850404032 := fork 4 5 0 56477797845381648 n974 n974 (by decide +kernel)
theorem n976 : No 3 7 275972569880768 := fork 1 5 56477797845381648 0 n800 n975 (by decide +kernel)
theorem n977 : No 3 7 275973106751680 := fork 1 4 0 0 n801 n976 (by decide +kernel)
theorem n978 : No 3 7 257744488684736 := fork 5 6 36814149039559248 47336475303678528 c105 c152 (by decide +kernel)
theorem n979 : No 3 7 258294244498624 := fork 4 5 55813581151753248 0 n909 n978 (by decide +kernel)
theorem n980 : No 3 7 185743656934592 := fork 4 5 38892226001375808 36673961273463888 c152 c192 (by decide +kernel)
theorem n981 : No 3 7 47205191834816 := fork 4 5 45744932205630288 36772917321012048 c196 c196 (by decide +kernel)
theorem n982 : No 3 7 187942680190144 := fork 5 6 0 0 n980 n981 (by decide +kernel)
theorem n983 : No 3 7 258311424367808 := fork 4 6 0 0 n979 n982 (by decide +kernel)
theorem n984 : No 3 7 275903610412224 := fork 2 6 54791293037125968 0 n615 n983 (by decide +kernel)
theorem n985 : No 3 7 275740401130688 := fork 5 6 54758178838286928 45819149273993808 c63 c104 (by decide +kernel)
theorem n986 : No 3 7 205388836822208 := fork 5 6 12536932314911328 38892226001375808 c81 c142 (by decide +kernel)
theorem n987 : No 3 7 275757580999872 := fork 4 6 0 0 n985 n986 (by decide +kernel)
theorem n988 : No 3 7 275216415120576 := fork 5 6 55312745014498608 55312745014498608 n638 n653 (by decide +kernel)
theorem n989 : No 3 7 275766170934464 := fork 4 5 0 0 n987 n988 (by decide +kernel)
theorem n990 : No 3 7 255425206869184 := fork 4 6 20315032153040448 36675765174412368 c131 c139 (by decide +kernel)
theorem n991 : No 3 7 255974962683072 := fork 4 5 56403065411289648 0 n833 n990 (by decide +kernel)
theorem n992 : No 3 7 117419317714112 := fork 4 5 1908933984997414 36676022873494608 c153 c125 (by decide +kernel)
theorem n993 : No 3 7 47067753405632 := fork 4 5 38883593083560768 36673961273463888 c322 c187 (by decide +kernel)
theorem n994 : No 3 7 117436497583296 := fork 4 6 0 0 n992 n993 (by decide +kernel)
theorem n995 : No 3 7 258173985938624 := fork 5 6 0 0 n991 n994 (by decide +kernel)
theorem n996 : No 3 7 275766171983040 := fork 2 6 0 0 n989 n995 (by decide +kernel)
theorem n997 : No 3 7 275903610936512 := fork 2 5 0 0 n984 n996 (by decide +kernel)
theorem n998 : No 3 7 275876767128768 := fork 2 6 55347791949600048 56477797845381648 n638 n990 (by decide +kernel)
theorem n999 : No 3 7 273540305444032 := fork 2 6 55215721704138048 21438724482082368 c59 c74 (by decide +kernel)
theorem n1000 : No 3 7 135001840344256 := fork 2 6 45683084693214288 2370728852013094 c121 c109 (by decide +kernel)
theorem n1001 : No 3 7 275739328699584 := fork 5 6 0 0 n999 n1000 (by decide +kernel)
theorem n1002 : No 3 7 275876767653056 := fork 2 5 0 0 n998 n1001 (by decide +kernel)
theorem n1003 : No 3 7 205525202296000 := fork 2 5 55347791949600048 55347791949600048 n653 n617 (by decide +kernel)
theorem n1004 : No 3 7 185733994044608 := fork 2 5 45683084693214288 1911510967406614 c125 c72 (by decide +kernel)
theorem n1005 : No 3 7 187933017300160 := fork 5 6 0 55353976702571808 n1004 n765 (by decide +kernel)
theorem n1006 : No 3 7 205525203344576 := fork 2 6 0 0 n1003 n1005 (by decide +kernel)
theorem n1007 : No 3 7 275893947522240 := fork 4 6 0 0 n1002 n1006 (by decide +kernel)
theorem n1008 : No 3 7 275335600200896 := fork 5 6 54791164188103248 12569917664727648 c63 c81 (by decide +kernel)
theorem n1009 : No 3 7 275335601249472 := fork 2 6 0 56966006778708528 n1008 n833 (by decide +kernel)
theorem n1010 : No 3 7 134460674464960 := fork 2 6 54688084971885648 1909449382121494 c58 c72 (by decide +kernel)
theorem n1011 : No 3 7 275198162820288 := fork 5 6 56477797845381648 0 n999 n1010 (by decide +kernel)
theorem n1012 : No 3 7 275335601773760 := fork 2 5 0 0 n1009 n1011 (by decide +kernel)
theorem n1013 : No 3 7 202785013685440 := fork 2 6 36814149039559248 1911124420284454 c104 c153 (by decide +kernel)
theorem n1014 : No 3 7 202785014209728 := fork 2 5 0 56477797845381648 n1013 n1000 (by decide +kernel)
theorem n1015 : No 3 7 64246548061376 := fork 2 5 47336475303678528 36676022873494608 c142 c127 (by decide +kernel)
theorem n1016 : No 3 7 46654363065536 := fork 2 5 47327842385863488 3494421181055014 c322 c103 (by decide +kernel)
theorem n1017 : No 3 7 64246549109952 := fork 2 6 0 0 n1015 n1016 (by decide +kernel)
theorem n1018 : No 3 7 204984037465280 := fork 5 6 0 0 n1014 n1017 (by decide +kernel)
theorem n1019 : No 3 7 275352781642944 := fork 4 6 0 0 n1012 n1018 (by decide +kernel)
theorem n1020 : No 3 7 275902537456832 := fork 4 5 0 0 n1007 n1019 (by decide +kernel)
theorem n1021 : No 3 7 275903611198656 := fork 2 4 0 0 n997 n1020 (by decide +kernel)
theorem n1022 : No 3 7 275903611329728 := fork 2 3 0 57003244145349408 n1021 n515 (by decide +kernel)
theorem n1023 : No 3 7 238374319873216 := fork 4 6 12462457579779168 36708621642777168 c90 c352 (by decide +kernel)
theorem n1024 : No 3 7 238382909807808 := fork 4 5 0 54791293037125968 n1023 n826 (by decide +kernel)
theorem n1025 : No 3 7 99827264838848 := fork 4 5 45709498708542288 36708621642777168 c353 c308 (by decide +kernel)
theorem n1026 : No 3 7 29475700530368 := fork 4 5 38885654667866688 36708621642777168 c314 c305 (by decide +kernel)
theorem n1027 : No 3 7 99844444708032 := fork 4 6 0 0 n1025 n1026 (by decide +kernel)
theorem n1028 : No 3 7 240581933063360 := fork 5 6 0 0 n1024 n1027 (by decide +kernel)
theorem n1029 : No 3 7 240719372016832 := fork 2 5 54791293037125968 0 n622 n1028 (by decide +kernel)
theorem n1030 : No 3 7 170203525471424 := fork 5 6 3562840011251734 45678574944068688 c220 c263 (by decide +kernel)
theorem n1031 : No 3 7 240572269649088 := fork 4 6 56902355363504448 0 n978 n1030 (by decide +kernel)
theorem n1032 : No 3 7 240580859583680 := fork 4 5 0 56477797845381648 n1031 n1031 (by decide +kernel)
theorem n1033 : No 3 7 240718298537152 := fork 2 5 56477797845381648 0 n1028 n1032 (by decide +kernel)
theorem n1034 : No 3 7 240719372278976 := fork 2 4 0 0 n1029 n1033 (by decide +kernel)
theorem n1035 : No 3 7 220902393961664 := fork 2 5 3525352996745734 3562840011251734 c220 c239 (by decide +kernel)
theorem n1036 : No 3 7 220901320481984 := fork 2 5 20877973520459328 18694755725690448 c150 c191 (by decide +kernel)
theorem n1037 : No 3 7 220902394223808 := fork 2 4 0 0 n1035 n1036 (by decide +kernel)
theorem n1038 : No 3 7 220910984158400 := fork 4 5 0 56477797845381648 n1037 n1037 (by decide +kernel)
theorem n1039 : No 3 7 82372518272192 := fork 4 5 45676513359705168 47329903970169408 c307 c263 (by decide +kernel)
theorem n1040 : No 3 7 82235079843008 := fork 4 5 20871531036030528 20308718518613568 c323 c264 (by decide +kernel)
theorem n1041 : No 3 7 82372518796480 := fork 2 5 0 0 n1039 n1040 (by decide +kernel)
theorem n1042 : No 3 7 82371445316800 := fork 4 5 55912537199301408 56966006778708528 n779 n933 (by decide +kernel)
theorem n1043 : No 3 7 82372519058624 := fork 2 4 0 0 n1041 n1042 (by decide +kernel)
theorem n1044 : No 3 7 223110007413952 := fork 5 6 0 0 n1038 n1043 (by decide +kernel)
theorem n1045 : No 3 7 152758443105472 := fork 5 6 56477797845381648 10318232657536353 n1043 n474 (by decide +kernel)
theorem n1046 : No 3 7 223127187283136 := fork 4 6 0 0 n1044 n1045 (by decide +kernel)
theorem n1047 : No 3 7 240719373327552 := fork 2 6 0 0 n1034 n1046 (by decide +kernel)
theorem n1048 : No 3 7 240693593955520 := fork 2 5 54723260754051408 55285815570416928 n940 n941 (by decide +kernel)
theorem n1049 : No 3 7 220902385704128 := fork 2 5 45678961507898448 18731993108059728 c208 c128 (by decide +kernel)
theorem n1050 : No 3 7 223101408959680 := fork 5 6 0 55285815570416928 n1049 n962 (by decide +kernel)
theorem n1051 : No 3 7 240693595004096 := fork 2 6 0 0 n1048 n1050 (by decide +kernel)
theorem n1052 : No 3 7 238493497744576 := fork 2 6 20877973520459328 20877973520459328 c149 c148 (by decide +kernel)
theorem n1053 : No 3 7 238356059315392 := fork 2 6 21438724482082368 2371244249137174 c75 c24 (by decide +kernel)
theorem n1054 : No 3 7 238493498268864 := fork 2 5 0 0 n1052 n1053 (by decide +kernel)
theorem n1055 : No 3 7 99955033169088 := fork 2 6 55912537199301408 55912537199301408 n750 n787 (by decide +kernel)
theorem n1056 : No 3 7 240692521524416 := fork 5 6 0 0 n1054 n1055 (by decide +kernel)
theorem n1057 : No 3 7 240693595266240 := fork 2 4 0 0 n1051 n1056 (by decide +kernel)
theorem n1058 : No 3 7 237953405344960 := fork 2 6 36814149039559248 36673961273463888 c98 c208 (by decide +kernel)
theorem n1059 : No 3 7 237953405869248 := fork 2 5 0 56477797845381648 n1058 n1052 (by decide +kernel)
theorem n1060 : No 3 7 99414939720896 := fork 2 5 47328228949693248 20313228252091968 c211 c204 (by decide +kernel)
theorem n1061 : No 3 7 81822754725056 := fork 2 5 46305296571966768 20313228252091968 c280 c203 (by decide +kernel)
theorem n1062 : No 3 7 99414940769472 := fork 2 6 0 0 n1060 n1061 (by decide +kernel)
theorem n1063 : No 3 7 240152429124800 := fork 5 6 0 0 n1059 n1062 (by decide +kernel)
theorem n1064 : No 3 7 237952331865280 := fork 2 6 10353714521118048 18767040043161168 c98 c128 (by decide +kernel)
theorem n1065 : No 3 7 237952332389568 := fork 2 5 0 56477797845381648 n1064 n1053 (by decide +kernel)
theorem n1066 : No 3 7 81821681245376 := fork 2 5 20873592620394048 3492746142892054 c279 c15 (by decide +kernel)
theorem n1067 : No 3 7 99413867289792 := fork 2 6 56968068363010848 0 n959 n1066 (by decide +kernel)
theorem n1068 : No 3 7 240151355645120 := fork 5 6 0 0 n1065 n1067 (by decide +kernel)
theorem n1069 : No 3 7 240152429386944 := fork 2 4 0 0 n1063 n1068 (by decide +kernel)
theorem n1070 : No 3 7 240702185200832 := fork 4 5 0 0 n1057 n1069 (by decide +kernel)
theorem n1071 : No 3 7 168151596063936 := fork 2 4 54723260754051408 56337481261723968 n943 n1060 (by decide +kernel)
theorem n1072 : No 3 7 168014157634752 := fork 4 5 56405126995591968 55877361414198048 n959 n750 (by decide +kernel)
theorem n1073 : No 3 7 168151596588224 := fork 2 5 0 0 n1071 n1072 (by decide +kernel)
theorem n1074 : No 3 7 150550821395648 := fork 2 5 37333281687348528 20312841688262208 c280 c279 (by decide +kernel)
theorem n1075 : No 3 7 150549747915968 := fork 2 5 20873979184223808 3494807728177174 c203 c15 (by decide +kernel)
theorem n1076 : No 3 7 150550821657792 := fork 2 4 0 0 n1074 n1075 (by decide +kernel)
theorem n1077 : No 3 7 150009655778496 := fork 2 5 55283625135129888 55877361414198048 n962 n787 (by decide +kernel)
theorem n1078 : No 3 7 150559411592384 := fork 4 5 0 0 n1076 n1077 (by decide +kernel)
theorem n1079 : No 3 7 168151597636800 := fork 2 6 0 0 n1073 n1078 (by decide +kernel)
theorem n1080 : No 3 7 29613131226304 := fork 2 5 54723260754051408 56900293779140928 n944 n1061 (by decide +kernel)
theorem n1081 : No 3 7 29603467812032 := fork 2 5 45678961507898448 3492230745767974 c203 c75 (by decide +kernel)
theorem n1082 : No 3 7 29062301932736 := fork 2 5 38883593083560768 3494421181055014 c280 c75 (by decide +kernel)
theorem n1083 : No 3 7 29612057746624 := fork 4 5 0 0 n1081 n1082 (by decide +kernel)
theorem n1084 : No 3 7 29613131488448 := fork 2 4 0 0 n1080 n1083 (by decide +kernel)
theorem n1085 : No 3 7 29613132537024 := fork 2 6 0 11967500100313953 n1084 n445 (by decide +kernel)
theorem n1086 : No 3 7 170350620892352 := fork 5 6 0 0 n1079 n1085 (by decide +kernel)
theorem n1087 : No 3 7 240719365070016 := fork 4 6 0 0 n1070 n1086 (by decide +kernel)
theorem n1088 : No 3 7 240719373458624 := fork 2 3 0 0 n1047 n1087 (by decide +kernel)
theorem n1089 : No 3 7 275903745547456 := fork 3 6 0 0 n1022 n1088 (by decide +kernel)
theorem n1090 : No 3 7 275628799614144 := fork 2 6 54791293037125968 56937273447617568 n628 n914 (by decide +kernel)
theorem n1091 : No 3 7 275601955282112 := fork 5 6 54687956122805328 56897974496731968 c65 c64 (by decide +kernel)
theorem n1092 : No 3 7 275619135151296 := fork 4 6 0 56931088694645808 n1091 n803 (by decide +kernel)
theorem n1093 : No 3 7 134340480916672 := fork 4 6 12466709599429728 36772530757182288 c90 c353 (by decide +kernel)
theorem n1094 : No 3 7 275077969272000 := fork 5 6 56411827146670608 0 n985 n1093 (by decide +kernel)
theorem n1095 : No 3 7 275627725085888 := fork 4 5 0 0 n1092 n1094 (by decide +kernel)
theorem n1096 : No 3 7 275627726134464 := fork 2 6 0 56937273447617568 n1095 n877 (by decide +kernel)
theorem n1097 : No 3 7 275628799876288 := fork 2 4 0 0 n1090 n1096 (by decide +kernel)
theorem n1098 : No 3 7 273283746946240 := fork 4 6 54683704103154768 12530489861874528 c65 c71 (by decide +kernel)
theorem n1099 : No 3 7 255691561950400 := fork 4 6 12462457579779168 10287486107657568 c85 c122 (by decide +kernel)
theorem n1100 : No 3 7 273283747994816 := fork 2 6 0 0 n1098 n1099 (by decide +kernel)
theorem n1101 : No 3 7 273265494645952 := fork 2 6 54683704103154768 18795644538992208 c61 c109 (by decide +kernel)
theorem n1102 : No 3 7 202913930337472 := fork 2 6 54683704103154768 3033012829827094 c62 c123 (by decide +kernel)
theorem n1103 : No 3 7 273282674515136 := fork 4 6 0 0 n1101 n1102 (by decide +kernel)
theorem n1104 : No 3 7 273283748256960 := fork 2 4 0 0 n1100 n1103 (by decide +kernel)
theorem n1105 : No 3 7 134728103025856 := fork 2 6 12462457579779168 3525731491786774 c86 c163 (by decide +kernel)
theorem n1106 : No 3 7 134727029546176 := fork 2 6 10355647257322848 18696817325721168 c112 c126 (by decide +kernel)
theorem n1107 : No 3 7 134728103288000 := fork 2 4 0 0 n1105 n1106 (by decide +kernel)
theorem n1108 : No 3 7 64376537930944 := fork 2 4 36772530757182288 10285295642879328 c356 c308 (by decide +kernel)
theorem n1109 : No 3 7 46784352935104 := fork 2 4 20312841688262208 3562840011251734 c324 c183 (by decide +kernel)
theorem n1110 : No 3 7 64376538979520 := fork 2 6 0 0 n1108 n1109 (by decide +kernel)
theorem n1111 : No 3 7 134745283157184 := fork 4 6 0 0 n1107 n1110 (by decide +kernel)
theorem n1112 : No 3 7 275482771512512 := fork 5 6 0 0 n1104 n1111 (by decide +kernel)
theorem n1113 : No 3 7 274941605633216 := fork 5 6 56405126995591968 56411827146670608 n498 n1051 (by decide +kernel)
theorem n1114 : No 3 7 275491361447104 := fork 4 5 0 0 n1112 n1113 (by decide +kernel)
theorem n1115 : No 3 7 275628800400576 := fork 2 5 0 0 n1097 n1114 (by decide +kernel)
theorem n1116 : No 3 7 273402925341888 := fork 2 5 56411827146670608 56931088694645808 n1101 n670 (by decide +kernel)
theorem n1117 : No 3 7 134864459717824 := fork 2 6 45682955844133968 20877973520459328 c131 c135 (by decide +kernel)
theorem n1118 : No 3 7 134727021288640 := fork 2 6 21438724482082368 1843478667743254 c79 c22 (by decide +kernel)
theorem n1119 : No 3 7 134864460242112 := fork 2 5 0 0 n1117 n1118 (by decide +kernel)
theorem n1120 : No 3 7 275601948597440 := fork 5 6 0 0 n1116 n1119 (by decide +kernel)
theorem n1121 : No 3 7 275603022339264 := fork 2 4 55917046915093008 0 n1104 n1120 (by decide +kernel)
theorem n1122 : No 3 7 203052433988800 := fork 2 6 56335290828395328 20315289852122688 c64 c136 (by decide +kernel)
theorem n1123 : No 3 7 203052434513088 := fork 2 5 0 56411827146670608 n1122 n1117 (by decide +kernel)
theorem n1124 : No 3 7 64513968364736 := fork 2 5 11440169416987488 36676022873494608 c188 c150 (by decide +kernel)
theorem n1125 : No 3 7 46921783368896 := fork 2 5 10285295642879328 20312841688262208 c298 c319 (by decide +kernel)
theorem n1126 : No 3 7 64513969413312 := fork 2 6 0 0 n1124 n1125 (by decide +kernel)
theorem n1127 : No 3 7 205251457768640 := fork 5 6 0 0 n1123 n1126 (by decide +kernel)
theorem n1128 : No 3 7 203051361033408 := fork 2 5 56411827146670608 56411827146670608 n1106 n1118 (by decide +kernel)
theorem n1129 : No 3 7 64512894885056 := fork 2 5 10322790741841248 1911510967406614 c125 c99 (by decide +kernel)
theorem n1130 : No 3 7 46920709889216 := fork 2 5 20873592620394048 3494807728177174 c312 c18 (by decide +kernel)
theorem n1131 : No 3 7 64512895933632 := fork 2 6 0 0 n1129 n1130 (by decide +kernel)
theorem n1132 : No 3 7 205250384288960 := fork 5 6 0 0 n1128 n1131 (by decide +kernel)
theorem n1133 : No 3 7 205251458030784 := fork 2 4 0 0 n1127 n1132 (by decide +kernel)
theorem n1134 : No 3 7 275620202208448 := fork 4 6 0 0 n1121 n1133 (by decide +kernel)
theorem n1135 : No 3 7 272880013073600 := fork 2 5 56411827146670608 56368018478146608 n1002 n437 (by decide +kernel)
theorem n1136 : No 3 7 134341546400960 := fork 2 4 54721199168766288 56337481261723968 n826 n978 (by decide +kernel)
theorem n1137 : No 3 7 116749361405120 := fork 4 6 56411827146670608 57003244145349408 n1036 n779 (by decide +kernel)
theorem n1138 : No 3 7 134341547449536 := fork 2 6 0 0 n1136 n1137 (by decide +kernel)
theorem n1139 : No 3 7 134341547973824 := fork 2 5 0 56411827146670608 n1138 n1056 (by decide +kernel)
theorem n1140 : No 3 7 275079036329152 := fork 5 6 0 0 n1135 n1139 (by decide +kernel)
theorem n1141 : No 3 7 275628792143040 := fork 4 5 0 0 n1134 n1140 (by decide +kernel)
theorem n1142 : No 3 7 275628800531648 := fork 2 3 0 0 n1115 n1141 (by decide +kernel)
theorem n1143 : No 3 7 220644762508480 := fork 4 6 27664451308315728 29313718750110528 c355 c327 (by decide +kernel)
theorem n1144 : No 3 7 238236948552896 := fork 2 6 54754184517661008 0 n625 n1143 (by decide +kernel)
theorem n1145 : No 3 7 238218695204032 := fork 2 6 12495571778618208 10252568024401248 c71 c122 (by decide +kernel)
theorem n1146 : No 3 7 167867130895552 := fork 2 6 27730422006047568 19747967588324928 c356 c324 (by decide +kernel)
theorem n1147 : No 3 7 238235875073216 := fork 4 6 0 0 n1145 n1146 (by decide +kernel)
theorem n1148 : No 3 7 238236948815040 := fork 2 4 0 0 n1144 n1147 (by decide +kernel)
theorem n1149 : No 3 7 237695781887168 := fork 2 4 54754184517661008 56411827146670608 n613 n986 (by decide +kernel)
theorem n1150 : No 3 7 220086417022144 := fork 2 4 29322093968843328 27664580173063248 c152 c189 (by decide +kernel)
theorem n1151 : No 3 7 220103596891328 := fork 4 6 0 55316610484024608 n1150 n766 (by decide +kernel)
theorem n1152 : No 3 7 237695782935744 := fork 2 6 0 0 n1149 n1151 (by decide +kernel)
theorem n1153 : No 3 7 238245538749632 := fork 4 5 0 0 n1148 n1152 (by decide +kernel)
theorem n1154 : No 3 7 238108100320448 := fork 4 5 56411827146670608 56405126995591968 n1127 n505 (by decide +kernel)
theorem n1155 : No 3 7 238245539273920 := fork 2 5 0 0 n1153 n1154 (by decide +kernel)
theorem n1156 : No 3 7 99552454040768 := fork 4 5 27769592109818448 29313847614858048 c350 c211 (by decide +kernel)
theorem n1157 : No 3 7 99689892994240 := fork 2 5 54791293037125968 0 n630 n1156 (by decide +kernel)
theorem n1158 : No 3 7 99680229579968 := fork 2 5 11932759216964448 10252568024401248 c188 c125 (by decide +kernel)
theorem n1159 : No 3 7 99139063700672 := fork 2 5 27769592109818448 10248315989083488 c352 c208 (by decide +kernel)
theorem n1160 : No 3 7 99688819514560 := fork 4 5 0 0 n1158 n1159 (by decide +kernel)
theorem n1161 : No 3 7 99689893256384 := fork 2 4 0 0 n1157 n1160 (by decide +kernel)
theorem n1162 : No 3 7 29337254681792 := fork 4 5 46769153039880768 29319903504065088 c328 c314 (by decide +kernel)
theorem n1163 : No 3 7 29338328423616 := fork 2 4 54791293037125968 0 n631 n1162 (by decide +kernel)
theorem n1164 : No 3 7 29192300059840 := fork 2 4 29319903504065088 27664451308315728 c328 c264 (by decide +kernel)
theorem n1165 : No 3 7 28651134180544 := fork 2 4 36702565753570128 37757968051491648 c206 c280 (by decide +kernel)
theorem n1166 : No 3 7 29200889994432 := fork 4 5 0 0 n1164 n1165 (by decide +kernel)
theorem n1167 : No 3 7 29338328947904 := fork 2 5 0 0 n1163 n1166 (by decide +kernel)
theorem n1168 : No 3 7 99707073125568 := fork 4 6 0 0 n1161 n1167 (by decide +kernel)
theorem n1169 : No 3 7 82089118063808 := fork 2 5 46765029871211328 19750029173610048 c327 c313 (by decide +kernel)
theorem n1170 : No 3 7 82089118325952 := fork 2 4 0 55912537199301408 n1169 n772 (by decide +kernel)
theorem n1171 : No 3 7 81547951922368 := fork 2 4 29319903504065088 3562719215292934 c263 c221 (by decide +kernel)
theorem n1172 : No 3 7 81547952446656 := fork 2 5 0 56411827146670608 n1171 n1074 (by decide +kernel)
theorem n1173 : No 3 7 82097708260544 := fork 4 5 0 0 n1170 n1172 (by decide +kernel)
theorem n1174 : No 3 7 82114888129728 := fork 4 6 0 11969561684619873 n1173 n548 (by decide +kernel)
theorem n1175 : No 3 7 99707074174144 := fork 2 6 0 0 n1168 n1174 (by decide +kernel)
theorem n1176 : No 3 7 240444562529472 := fork 5 6 0 0 n1155 n1175 (by decide +kernel)
theorem n1177 : No 3 7 238219760688320 := fork 2 4 55917046915093008 56411827146670608 n1105 n1102 (by decide +kernel)
theorem n1178 : No 3 7 167868195331264 := fork 2 4 36708621642777168 10248187124335968 c350 c308 (by decide +kernel)
theorem n1179 : No 3 7 150276010335424 := fork 2 4 20308718518613568 3525731491786774 c313 c183 (by decide +kernel)
theorem n1180 : No 3 7 167868196379840 := fork 2 6 0 0 n1178 n1179 (by decide +kernel)
theorem n1181 : No 3 7 238236940557504 := fork 4 6 0 0 n1177 n1180 (by decide +kernel)
theorem n1182 : No 3 7 238236941081792 := fork 2 5 0 56411827146670608 n1181 n1132 (by decide +kernel)
theorem n1183 : No 3 7 237695775202496 := fork 2 5 56411827146670608 56405126995591968 n1006 n512 (by decide +kernel)
theorem n1184 : No 3 7 238245531016384 := fork 4 5 0 0 n1182 n1183 (by decide +kernel)
theorem n1185 : No 3 7 99681295064256 := fork 2 4 55917046915093008 55912537199301408 n1108 n749 (by decide +kernel)
theorem n1186 : No 3 7 99140128660672 := fork 2 4 36774592341488208 3525731491786774 c308 c220 (by decide +kernel)
theorem n1187 : No 3 7 99002690231488 := fork 2 4 20308847383361088 18795644538992208 c204 c100 (by decide +kernel)
theorem n1188 : No 3 7 99140129184960 := fork 2 5 0 0 n1186 n1187 (by decide +kernel)
theorem n1189 : No 3 7 99689884998848 := fork 4 5 0 0 n1185 n1188 (by decide +kernel)
theorem n1190 : No 3 7 82088036326592 := fork 2 5 20871531036030528 3525731491786774 c319 c18 (by decide +kernel)
theorem n1191 : No 3 7 82089110068416 := fork 2 4 55917046915093008 0 n1109 n1190 (by decide +kernel)
theorem n1192 : No 3 7 81547943664832 := fork 2 4 20312841688262208 3525731491786774 c264 c186 (by decide +kernel)
theorem n1193 : No 3 7 81547944189120 := fork 2 5 0 56411827146670608 n1192 n1075 (by decide +kernel)
theorem n1194 : No 3 7 82097700003008 := fork 4 5 0 0 n1191 n1193 (by decide +kernel)
theorem n1195 : No 3 7 99689886047424 := fork 2 6 0 0 n1189 n1194 (by decide +kernel)
theorem n1196 : No 3 7 29338319903936 := fork 4 5 38885654667866688 36774592341488208 c328 c305 (by decide +kernel)
theorem n1197 : No 3 7 29337246424256 := fork 4 5 45676513359705168 36669451539985488 c264 c263 (by decide +kernel)
theorem n1198 : No 3 7 29338320166080 := fork 2 4 0 0 n1196 n1197 (by decide +kernel)
theorem n1199 : No 3 7 29192291802304 := fork 2 4 36673574709634128 3562840011251734 c264 c70 (by decide +kernel)
theorem n1200 : No 3 7 29200881736896 := fork 4 5 0 56411827146670608 n1199 n1081 (by decide +kernel)
theorem n1201 : No 3 7 29338320690368 := fork 2 5 0 0 n1198 n1200 (by decide +kernel)
theorem n1202 : No 3 7 29338321738944 := fork 2 6 0 11969561684619873 n1201 n552 (by decide +kernel)
theorem n1203 : No 3 7 99707065916608 := fork 4 6 0 0 n1195 n1202 (by decide +kernel)
theorem n1204 : No 3 7 240444554271936 := fork 5 6 0 0 n1184 n1203 (by decide +kernel)
theorem n1205 : No 3 7 240444562660544 := fork 2 3 0 0 n1176 n1204 (by decide +kernel)
theorem n1206 : No 3 7 275628934749376 := fork 3 6 0 0 n1142 n1205 (by decide +kernel)
theorem n1207 : No 3 7 275903812656320 := fork 3 5 0 0 n1089 n1206 (by decide +kernel)
theorem n1208 : No 3 7 275903846210752 := fork 3 4 0 56972578078802448 n1207 n1207 (by decide +kernel)
theorem n1209 : No 3 7 275972565687488 := fork 1 5 56411827146670608 0 n975 n1208 (by decide +kernel)
theorem n1210 : No 3 7 275973102558400 := fork 1 4 56972578078802448 0 n976 n1209 (by decide +kernel)
theorem n1211 : No 3 7 275973106752704 := fork 1 3 0 0 n977 n1210 (by decide +kernel)
theorem n1212 : No 3 7 258285654531776 := fork 5 6 12569917664727648 11976181353288288 c75 c145 (by decide +kernel)
theorem n1213 : No 3 7 257744488652480 := fork 5 6 12536932314911328 11976181353288288 c75 c146 (by decide +kernel)
theorem n1214 : No 3 7 258294244466368 := fork 4 5 0 0 n1212 n1213 (by decide +kernel)
theorem n1215 : No 3 7 185743656902336 := fork 4 5 11448415770972768 11448415770972768 c146 c145 (by decide +kernel)
theorem n1216 : No 3 7 187942680157888 := fork 5 6 0 55353976702571808 n1215 n789 (by decide +kernel)
theorem n1217 : No 3 7 258311424335552 := fork 4 6 0 0 n1214 n1216 (by decide +kernel)
theorem n1218 : No 3 7 255829000347328 := fork 4 6 12537061163934048 11481529984557408 c70 c99 (by decide +kernel)
theorem n1219 : No 3 7 255837590281920 := fork 4 5 0 56411827146670608 n1218 n1212 (by decide +kernel)
theorem n1220 : No 3 7 117281945312960 := fork 4 5 12040219332325728 11481529984557408 c99 c100 (by decide +kernel)
theorem n1221 : No 3 7 46930381004480 := fork 4 5 3455387980346374 3455363821089814 c79 c256 (by decide +kernel)
theorem n1222 : No 3 7 117299125182144 := fork 4 6 0 0 n1220 n1221 (by decide +kernel)
theorem n1223 : No 3 7 258036613537472 := fork 5 6 0 0 n1219 n1222 (by decide +kernel)
theorem n1224 : No 3 7 258311491444416 := fork 3 5 0 0 n1217 n1223 (by decide +kernel)
theorem n1225 : No 3 7 187657165496000 := fork 5 6 10916655884620128 3457320714707974 c100 c75 (by decide +kernel)
theorem n1226 : No 3 7 258025909673664 := fork 4 6 56972578078802448 0 n1213 n1225 (by decide +kernel)
theorem n1227 : No 3 7 258034499608256 := fork 4 5 0 56477797845381648 n1226 n1226 (by decide +kernel)
theorem n1228 : No 3 7 258309377515200 := fork 3 5 56477797845381648 0 n1223 n1227 (by decide +kernel)
theorem n1229 : No 3 7 258311524998848 := fork 3 4 0 0 n1224 n1228 (by decide +kernel)
theorem n1230 : No 3 7 220902494068416 := fork 3 4 55917046915093008 56972578078802448 n1220 n1215 (by decide +kernel)
theorem n1231 : No 3 7 220911084003008 := fork 4 5 0 56477797845381648 n1230 n1230 (by decide +kernel)
theorem n1232 : No 3 7 82372518239936 := fork 4 5 3457288501404694 3455259130344454 c256 c75 (by decide +kernel)
theorem n1233 : No 3 7 82097707441856 := fork 4 5 3457320714707974 3459639999075334 c79 c75 (by decide +kernel)
theorem n1234 : No 3 7 82372585348800 := fork 3 5 0 0 n1232 n1233 (by decide +kernel)
theorem n1235 : No 3 7 82370471419584 := fork 4 5 55351786269127968 56972578078802448 n789 n1221 (by decide +kernel)
theorem n1236 : No 3 7 82372618903232 := fork 3 4 0 0 n1234 n1235 (by decide +kernel)
theorem n1237 : No 3 7 223110107258560 := fork 5 6 0 0 n1231 n1236 (by decide +kernel)
theorem n1238 : No 3 7 12020953931456 := fork 4 5 11969610019779168 11441844437463648 c248 c248 (by decide +kernel)
theorem n1239 : No 3 7 11746143133376 := fork 4 5 54125135823770629 11375873738752608 c60 c248 (by decide +kernel)
theorem n1240 : No 3 7 12021021040320 := fork 3 5 0 0 n1238 n1239 (by decide +kernel)
theorem n1241 : No 3 7 12021054594752 := fork 3 4 0 56972578078802448 n1240 n1240 (by decide +kernel)
theorem n1242 : No 3 7 152758542950080 := fork 5 6 56477797845381648 0 n1236 n1241 (by decide +kernel)
theorem n1243 : No 3 7 223127287127744 := fork 4 6 0 0 n1237 n1242 (by decide +kernel)
theorem n1244 : No 3 7 258311659216576 := fork 3 6 0 0 n1229 n1243 (by decide +kernel)
theorem n1245 : No 3 7 275903845260992 := fork 2 6 57005434578678048 0 n538 n1244 (by decide +kernel)
theorem n1246 : No 3 7 275740401098432 := fork 5 6 12569917664727648 12569917664727648 c77 c78 (by decide +kernel)
theorem n1247 : No 3 7 205388836789952 := fork 5 6 12536932314911328 11976181353288288 c80 c132 (by decide +kernel)
theorem n1248 : No 3 7 275757580967616 := fork 4 6 0 0 n1246 n1247 (by decide +kernel)
theorem n1249 : No 3 7 134478926732992 := fork 4 6 12536932314911328 36781163674997328 c79 c138 (by decide +kernel)
theorem n1250 : No 3 7 275216415088320 := fork 5 6 57001311410069808 0 n671 n1249 (by decide +kernel)
theorem n1251 : No 3 7 275766170902208 := fork 4 5 0 0 n1248 n1250 (by decide +kernel)
theorem n1252 : No 3 7 238374319840960 := fork 4 6 12499952645390688 1348448807888134 c84 c102 (by decide +kernel)
theorem n1253 : No 3 7 238382909775552 := fork 4 5 0 55877876811322128 n1252 n1249 (by decide +kernel)
theorem n1254 : No 3 7 99827264806592 := fork 4 5 12040219332325728 1348448807888134 c97 c99 (by decide +kernel)
theorem n1255 : No 3 7 29475700498112 := fork 4 5 3455387980346374 3455363821089814 c78 c254 (by decide +kernel)
theorem n1256 : No 3 7 99844444675776 := fork 4 6 0 0 n1254 n1255 (by decide +kernel)
theorem n1257 : No 3 7 240581933031104 := fork 5 6 0 0 n1253 n1256 (by decide +kernel)
theorem n1258 : No 3 7 275766305119936 := fork 3 6 0 0 n1251 n1257 (by decide +kernel)
theorem n1259 : No 3 7 205386722860736 := fork 5 6 12532937994285408 12042280916689248 c84 c97 (by decide +kernel)
theorem n1260 : No 3 7 275755467038400 := fork 4 6 56972578078802448 0 n1246 n1259 (by decide +kernel)
theorem n1261 : No 3 7 273015277903552 := fork 4 6 12499952645390688 12532937994285408 c77 c80 (by decide +kernel)
theorem n1262 : No 3 7 134476812803776 := fork 4 6 12532937994285408 11481529984557408 c82 c101 (by decide +kernel)
theorem n1263 : No 3 7 275214301159104 := fork 5 6 0 0 n1261 n1262 (by decide +kernel)
theorem n1264 : No 3 7 275764056972992 := fork 4 5 0 0 n1260 n1263 (by decide +kernel)
theorem n1265 : No 3 7 170202484989632 := fork 5 6 1348577656968454 3457578413790214 c102 c78 (by decide +kernel)
theorem n1266 : No 3 7 240571229167296 := fork 4 6 56972578078802448 0 n1247 n1265 (by decide +kernel)
theorem n1267 : No 3 7 240579819101888 := fork 4 5 0 57003494058763009 n1266 n1266 (by decide +kernel)
theorem n1268 : No 3 7 275764191190720 := fork 3 6 0 0 n1264 n1267 (by decide +kernel)
theorem n1269 : No 3 7 275766338674368 := fork 3 4 0 0 n1258 n1268 (by decide +kernel)
theorem n1270 : No 3 7 134728269717184 := fork 3 4 56972578078802448 56972578078802448 n1262 n1249 (by decide +kernel)
theorem n1271 : No 3 7 64376571190976 := fork 3 4 11481529984557408 1348577656968454 c102 c99 (by decide +kernel)
theorem n1272 : No 3 7 29192333319872 := fork 3 4 3459639999075334 3457562307658774 c80 c254 (by decide +kernel)
theorem n1273 : No 3 7 64376705408704 := fork 3 6 0 0 n1271 n1272 (by decide +kernel)
theorem n1274 : No 3 7 134745449586368 := fork 4 6 0 0 n1270 n1273 (by decide +kernel)
theorem n1275 : No 3 7 275482937941696 := fork 5 6 56405642392716048 0 n1251 n1274 (by decide +kernel)
theorem n1276 : No 3 7 274941772062400 := fork 5 6 56403065411289648 56405642392716048 n441 n1217 (by decide +kernel)
theorem n1277 : No 3 7 275491527876288 := fork 4 5 0 0 n1275 n1276 (by decide +kernel)
theorem n1278 : No 3 7 275766405783232 := fork 3 5 0 0 n1269 n1277 (by decide +kernel)
theorem n1279 : No 3 7 220782134845120 := fork 4 6 12495442928616288 3488373329183494 c88 c82 (by decide +kernel)
theorem n1280 : No 3 7 255966506933952 := fork 3 6 55321249050797328 0 n1262 n1279 (by decide +kernel)
theorem n1281 : No 3 7 255966540488384 := fork 3 4 0 56972578078802448 n1280 n1280 (by decide +kernel)
theorem n1282 : No 3 7 255975130422976 := fork 4 5 0 55877876811322128 n1281 n1257 (by decide +kernel)
theorem n1283 : No 3 7 255700319624896 := fork 4 5 56405642392716048 56405126995591968 n1257 n524 (by decide +kernel)
theorem n1284 : No 3 7 255975197531840 := fork 3 5 0 0 n1282 n1283 (by decide +kernel)
theorem n1285 : No 3 7 117144506883776 := fork 4 5 12466709599429728 11474958682497888 c88 c100 (by decide +kernel)
theorem n1286 : No 3 7 117419384790720 := fork 3 5 55354234400613648 0 n1271 n1285 (by decide +kernel)
theorem n1287 : No 3 7 117419418345152 := fork 3 4 0 56972578078802448 n1286 n1286 (by decide +kernel)
theorem n1288 : No 3 7 47065639444160 := fork 4 5 3492367647851014 3459511149995014 c84 c82 (by decide +kernel)
theorem n1289 : No 3 7 47067786927808 := fork 3 4 55354234400613648 0 n1272 n1288 (by decide +kernel)
theorem n1290 : No 3 7 46784386195136 := fork 3 4 3488373329183494 3562719215292934 c84 c70 (by decide +kernel)
theorem n1291 : No 3 7 46792976129728 := fork 4 5 0 56405642392716048 n1290 n1232 (by decide +kernel)
theorem n1292 : No 3 7 47067854036672 := fork 3 5 0 0 n1289 n1291 (by decide +kernel)
theorem n1293 : No 3 7 117436598214336 := fork 4 6 0 0 n1287 n1292 (by decide +kernel)
theorem n1294 : No 3 7 11883515502272 := fork 4 5 3455387980346374 36708573307617873 c77 c68 (by decide +kernel)
theorem n1295 : No 3 7 11881401573056 := fork 4 5 3457578413790214 3558467197543174 c77 c77 (by decide +kernel)
theorem n1296 : No 3 7 11883549056704 := fork 3 4 0 0 n1294 n1295 (by decide +kernel)
theorem n1297 : No 3 7 11608738258624 := fork 4 5 56405642392716048 56405642392716048 n1294 n1238 (by decide +kernel)
theorem n1298 : No 3 7 11883616165568 := fork 3 5 0 0 n1296 n1297 (by decide +kernel)
theorem n1299 : No 3 7 82252360343232 := fork 4 6 56972578078802448 0 n1292 n1298 (by decide +kernel)
theorem n1300 : No 3 7 117436732432064 := fork 3 6 0 0 n1293 n1299 (by decide +kernel)
theorem n1301 : No 3 7 258174220787392 := fork 5 6 0 0 n1284 n1300 (by decide +kernel)
theorem n1302 : No 3 7 275766406831808 := fork 2 6 0 0 n1278 n1301 (by decide +kernel)
theorem n1303 : No 3 7 275903845785280 := fork 2 5 0 0 n1245 n1302 (by decide +kernel)
theorem n1304 : No 3 7 275902772305600 := fork 2 5 56477797845381648 55917039130464769 n1302 n1302 (by decide +kernel)
theorem n1305 : No 3 7 275903846047424 := fork 2 4 0 0 n1303 n1304 (by decide +kernel)
theorem n1306 : No 3 7 275903846178496 := fork 2 3 0 57003501843391248 n1305 n1305 (by decide +kernel)
theorem n1307 : No 3 7 275972565655232 := fork 1 5 56405642392716048 0 n1208 n1306 (by decide +kernel)
theorem n1308 : No 3 7 275973102526144 := fork 1 4 56968454910133008 0 n1209 n1307 (by decide +kernel)
theorem n1309 : No 3 7 275973106720448 := fork 1 3 57003501843391248 0 n1210 n1308 (by decide +kernel)
theorem n1310 : No 3 7 275973106753216 := fork 1 2 0 0 n1211 n1309 (by decide +kernel)
theorem n1311 : No 3 7 264960674430656 := fork 1 2 54791293037125968 57005434578678048 n730 n555 (by decide +kernel)
theorem n1312 : No 3 7 264823135330496 := fork 4 5 39061533628969488 39523328527319568 c98 c70 (by decide +kernel)
theorem n1313 : No 3 7 264821021401280 := fork 4 5 30056533397299728 37933847012594448 c98 c98 (by decide +kernel)
theorem n1314 : No 3 7 264823168884928 := fork 3 4 0 0 n1312 n1313 (by decide +kernel)
theorem n1315 : No 3 7 264548358086848 := fork 4 5 56405642392716048 54753797969556048 n1312 n713 (by decide +kernel)
theorem n1316 : No 3 7 264823235993792 := fork 3 5 0 0 n1314 n1315 (by decide +kernel)
theorem n1317 : No 3 7 264814075635904 := fork 3 5 48491220244247568 30542938457268528 c86 c90 (by decide +kernel)
theorem n1318 : No 3 7 264811961706688 := fork 3 5 30049962097205808 30445786297885248 c112 c84 (by decide +kernel)
theorem n1319 : No 3 7 264814109190336 := fork 3 4 0 0 n1317 n1318 (by decide +kernel)
theorem n1320 : No 3 7 264272876202176 := fork 3 4 39448982642372928 30580175825691408 c89 c86 (by decide +kernel)
theorem n1321 : No 3 7 264272943311040 := fork 3 5 0 54753797969556048 n1320 n712 (by decide +kernel)
theorem n1322 : No 3 7 264822699124928 := fork 4 5 0 0 n1319 n1321 (by decide +kernel)
theorem n1323 : No 3 7 264823235995840 := fork 1 4 0 0 n1316 n1322 (by decide +kernel)
theorem n1324 : No 3 7 264822594268352 := fork 4 5 12042152067666528 39452976962998848 c104 c85 (by decide +kernel)
theorem n1325 : No 3 7 264547783470272 := fork 4 5 12466709599429728 39446534509962048 c87 c73 (by decide +kernel)
theorem n1326 : No 3 7 264822661377216 := fork 3 5 0 0 n1324 n1325 (by decide +kernel)
theorem n1327 : No 3 7 264822694931648 := fork 3 4 0 56972578078802448 n1326 n1326 (by decide +kernel)
theorem n1328 : No 3 7 264823231802560 := fork 1 4 56972578078802448 0 n1322 n1327 (by decide +kernel)
theorem n1329 : No 3 7 264823235996864 := fork 1 3 0 0 n1323 n1328 (by decide +kernel)
theorem n1330 : No 3 7 264745825925312 := fork 1 4 39584918359380528 12495442928616288 c90 c87 (by decide +kernel)
theorem n1331 : No 3 7 264745821732032 := fork 1 4 54758178838286928 12464776863224928 c64 c72 (by decide +kernel)
theorem n1332 : No 3 7 264745825926336 := fork 1 3 0 0 n1330 n1331 (by decide +kernel)
theorem n1333 : No 3 7 264745859480768 := fork 3 4 0 56972578078802448 n1332 n1332 (by decide +kernel)
theorem n1334 : No 3 7 264204693598400 := fork 3 4 39446534509962048 56403065411289648 c84 c58 (by decide +kernel)
theorem n1335 : No 3 7 264204156729536 := fork 3 4 39446534509962048 54720812620661328 c85 c57 (by decide +kernel)
theorem n1336 : No 3 7 264204693600448 := fork 1 4 0 0 n1334 n1335 (by decide +kernel)
theorem n1337 : No 3 7 264202541923520 := fork 1 4 39446534509962048 12464519164142688 c81 c83 (by decide +kernel)
theorem n1338 : No 3 7 264204689407168 := fork 3 4 55312745014498608 0 n640 n1337 (by decide +kernel)
theorem n1339 : No 3 7 264204693601472 := fork 1 3 0 0 n1336 n1338 (by decide +kernel)
theorem n1340 : No 3 7 264754449415360 := fork 4 5 0 0 n1333 n1339 (by decide +kernel)
theorem n1341 : No 3 7 264479638617280 := fork 4 5 56972578078802448 54753797969556048 n1339 n474 (by decide +kernel)
theorem n1342 : No 3 7 264754516524224 := fork 3 5 0 0 n1340 n1341 (by decide +kernel)
theorem n1343 : No 3 7 264823236000960 := fork 1 5 0 0 n1329 n1342 (by decide +kernel)
theorem n1344 : No 3 7 264814541174464 := fork 1 5 11448544619995488 11481401135534688 c121 c110 (by decide +kernel)
theorem n1345 : No 3 7 264814004305600 := fork 1 5 12042152067666528 1243050260186374 c103 c12 (by decide +kernel)
theorem n1346 : No 3 7 264814541176512 := fork 1 4 0 0 n1344 n1345 (by decide +kernel)
theorem n1347 : No 3 7 264273375297216 := fork 1 5 57001311410069808 57001311410069808 n640 n673 (by decide +kernel)
theorem n1348 : No 3 7 264823131111104 := fork 4 5 0 0 n1346 n1347 (by decide +kernel)
theorem n1349 : No 3 7 264823135305408 := fork 1 3 55321249050797328 0 n1339 n1348 (by decide +kernel)
theorem n1350 : No 3 7 264812431438528 := fork 1 5 55910733313102128 30443982410703168 c58 c81 (by decide +kernel)
theorem n1351 : No 3 7 264812431440576 := fork 1 4 0 56972578078802448 n1350 n1344 (by decide +kernel)
theorem n1352 : No 3 7 264271265557184 := fork 1 4 37931656579273008 10916655884620128 c112 c104 (by decide +kernel)
theorem n1353 : No 3 7 264202546084544 := fork 1 4 11378064203530848 10916655884620128 c121 c103 (by decide +kernel)
theorem n1354 : No 3 7 264271265561280 := fork 1 5 0 0 n1352 n1353 (by decide +kernel)
theorem n1355 : No 3 7 264821021375168 := fork 4 5 0 0 n1351 n1354 (by decide +kernel)
theorem n1356 : No 3 7 264812427245248 := fork 1 5 54789231452762448 12532937994285408 c57 c83 (by decide +kernel)
theorem n1357 : No 3 7 264812427247296 := fork 1 4 0 56972578078802448 n1356 n1345 (by decide +kernel)
theorem n1358 : No 3 7 264202541891264 := fork 1 4 11477406814908768 2892317703943174 c110 c12 (by decide +kernel)
theorem n1359 : No 3 7 264271261368000 := fork 1 5 55877876811322128 0 n1331 n1358 (by decide +kernel)
theorem n1360 : No 3 7 264821017181888 := fork 4 5 0 0 n1357 n1359 (by decide +kernel)
theorem n1361 : No 3 7 264821021376192 := fork 1 3 0 0 n1355 n1360 (by decide +kernel)
theorem n1362 : No 3 7 264823168859840 := fork 3 4 0 0 n1349 n1361 (by decide +kernel)
theorem n1363 : No 3 7 264539768121024 := fork 1 3 56372657043878928 56405642392716048 n1318 n1324 (by decide +kernel)
theorem n1364 : No 3 7 264539231252160 := fork 3 4 56405642392716048 56966264476811568 n1331 n640 (by decide +kernel)
theorem n1365 : No 3 7 264539768123072 := fork 1 4 0 0 n1363 n1364 (by decide +kernel)
theorem n1366 : No 3 7 264539768127168 := fork 1 5 0 56405642392716048 n1365 n1348 (by decide +kernel)
theorem n1367 : No 3 7 263998602247872 := fork 1 5 57005434578678048 56403065411289648 n686 n445 (by decide +kernel)
theorem n1368 : No 3 7 264548358061760 := fork 4 5 0 0 n1366 n1367 (by decide +kernel)
theorem n1369 : No 3 7 264823235968704 := fork 3 5 0 0 n1362 n1368 (by decide +kernel)
theorem n1370 : No 3 7 264823236001472 := fork 1 2 0 0 n1343 n1369 (by decide +kernel)
theorem n1371 : No 3 7 264960674954944 := fork 2 5 0 0 n1311 n1370 (by decide +kernel)
theorem n1372 : No 3 7 264744819552448 := fork 3 5 21507143310198288 19917146399331888 c86 c112 (by decide +kernel)
theorem n1373 : No 3 7 264813539029184 := fork 1 5 55912923746423568 0 n1313 n1372 (by decide +kernel)
theorem n1374 : No 3 7 264813467727040 := fork 1 5 56931088694645808 54688084971885648 c58 c57 (by decide +kernel)
theorem n1375 : No 3 7 264538656928960 := fork 1 5 21500443160102448 54683704103154768 c90 c64 (by decide +kernel)
theorem n1376 : No 3 7 264813534835904 := fork 3 5 0 0 n1374 n1375 (by decide +kernel)
theorem n1377 : No 3 7 264813539030208 := fork 1 3 0 0 n1373 n1376 (by decide +kernel)
theorem n1378 : No 3 7 264813572584640 := fork 3 4 0 54788973754659408 n1377 n727 (by decide +kernel)
theorem n1379 : No 3 7 264813035715776 := fork 3 4 55912923746423568 56968068363010848 n1355 n548 (by decide +kernel)
theorem n1380 : No 3 7 264813572586688 := fork 1 4 0 0 n1378 n1379 (by decide +kernel)
theorem n1381 : No 3 7 264822162521280 := fork 4 5 0 56477797845381648 n1380 n1380 (by decide +kernel)
theorem n1382 : No 3 7 264813471889088 := fork 1 3 55354234400613648 55912923746423568 n1330 n1337 (by decide +kernel)
theorem n1383 : No 3 7 264538661086912 := fork 1 3 30551313644544528 12569917664727648 c86 c87 (by decide +kernel)
theorem n1384 : No 3 7 264469941614272 := fork 1 3 10912146167845728 12530489861874528 c104 c72 (by decide +kernel)
theorem n1385 : No 3 7 264538661091008 := fork 1 5 0 0 n1383 n1384 (by decide +kernel)
theorem n1386 : No 3 7 264813538997952 := fork 3 5 0 0 n1382 n1385 (by decide +kernel)
theorem n1387 : No 3 7 264813539000000 := fork 1 4 0 55912923746423568 n1386 n1360 (by decide +kernel)
theorem n1388 : No 3 7 264811425070784 := fork 1 4 54788973754659408 56968068363010848 n721 n552 (by decide +kernel)
theorem n1389 : No 3 7 264813572554432 := fork 3 4 0 0 n1387 n1388 (by decide +kernel)
theorem n1390 : No 3 7 264822162489024 := fork 4 5 0 56477797845381648 n1389 n1389 (by decide +kernel)
theorem n1391 : No 3 7 264822162521792 := fork 1 2 0 0 n1381 n1390 (by decide +kernel)
theorem n1392 : No 3 7 264959601475264 := fork 2 5 56477797845381648 0 n1370 n1391 (by decide +kernel)
theorem n1393 : No 3 7 264960675217088 := fork 2 4 0 0 n1371 n1392 (by decide +kernel)
theorem n1394 : No 3 7 264960675348160 := fork 2 3 0 57003501843391248 n1393 n1393 (by decide +kernel)
theorem n1395 : No 3 7 126215950758080 := fork 4 5 3487825718756134 39452976962998848 c239 c88 (by decide +kernel)
theorem n1396 : No 3 7 126215984312512 := fork 3 4 0 56368276177228848 n1395 n1035 (by decide +kernel)
theorem n1397 : No 3 7 125932583579840 := fork 3 4 3450982954439734 30445786297885248 c220 c88 (by decide +kernel)
theorem n1398 : No 3 7 125391417700544 := fork 3 4 37931270031168048 29487020729786928 c100 c100 (by decide +kernel)
theorem n1399 : No 3 7 125941173514432 := fork 4 5 0 0 n1397 n1398 (by decide +kernel)
theorem n1400 : No 3 7 126216051421376 := fork 3 5 0 0 n1396 n1399 (by decide +kernel)
theorem n1401 : No 3 7 126284770898112 := fork 1 5 56902355363504448 0 n961 n1400 (by decide +kernel)
theorem n1402 : No 3 7 126284133361856 := fork 4 5 46277078653551888 47327842385863488 c212 c355 (by decide +kernel)
theorem n1403 : No 3 7 126009322563776 := fork 4 5 46765029871211328 3459229292696614 c352 c220 (by decide +kernel)
theorem n1404 : No 3 7 126284200470720 := fork 3 5 0 0 n1402 n1403 (by decide +kernel)
theorem n1405 : No 3 7 126282086541504 := fork 4 5 55285815570416928 56900293779140928 n655 n904 (by decide +kernel)
theorem n1406 : No 3 7 126284234025152 := fork 3 4 0 0 n1404 n1405 (by decide +kernel)
theorem n1407 : No 3 7 126206891063488 := fork 3 5 3525352996745734 10876970338505568 c247 c352 (by decide +kernel)
theorem n1408 : No 3 7 126204777134272 := fork 3 5 45718002777277008 2468001826013974 c136 c102 (by decide +kernel)
theorem n1409 : No 3 7 126206924617920 := fork 3 4 0 0 n1407 n1408 (by decide +kernel)
theorem n1410 : No 3 7 125665691629760 := fork 3 4 3488373329183494 10876970338505568 c163 c355 (by decide +kernel)
theorem n1411 : No 3 7 125390880831680 := fork 3 4 29313847614858048 27800644770489168 c208 c99 (by decide +kernel)
theorem n1412 : No 3 7 125665758738624 := fork 3 5 0 0 n1410 n1411 (by decide +kernel)
theorem n1413 : No 3 7 126215514552512 := fork 4 5 0 0 n1409 n1412 (by decide +kernel)
theorem n1414 : No 3 7 126284234029248 := fork 1 5 0 0 n1406 n1413 (by decide +kernel)
theorem n1415 : No 3 7 126284770900160 := fork 1 4 0 0 n1401 n1414 (by decide +kernel)
theorem n1416 : No 3 7 126284666041536 := fork 1 5 55320991352755488 56972578078802448 n655 n1408 (by decide +kernel)
theorem n1417 : No 3 7 126275539238080 := fork 1 5 1904915505107734 1904947718411014 c128 c128 (by decide +kernel)
theorem n1418 : No 3 7 125734373358784 := fork 1 5 11976181353288288 11343274969470048 c136 c126 (by decide +kernel)
theorem n1419 : No 3 7 126284129172672 := fork 4 5 0 0 n1417 n1418 (by decide +kernel)
theorem n1420 : No 3 7 126284666043584 := fork 1 4 0 0 n1416 n1419 (by decide +kernel)
theorem n1421 : No 3 7 126009855241408 := fork 1 4 56902355363504448 56902355363504448 n904 n866 (by decide +kernel)
theorem n1422 : No 3 7 125941135768768 := fork 4 5 54753797969556048 55353976702571808 n1402 n949 (by decide +kernel)
theorem n1423 : No 3 7 126009855245504 := fork 1 5 0 0 n1421 n1422 (by decide +kernel)
theorem n1424 : No 3 7 126284733152448 := fork 3 5 0 0 n1420 n1423 (by decide +kernel)
theorem n1425 : No 3 7 126282552112320 := fork 1 5 56376522515485728 56972578078802448 n805 n1407 (by decide +kernel)
theorem n1426 : No 3 7 125732259429568 := fork 1 5 3492335434547734 10281301337978208 c247 c212 (by decide +kernel)
theorem n1427 : No 3 7 126282015243456 := fork 4 5 56972578078802448 0 n1417 n1426 (by decide +kernel)
theorem n1428 : No 3 7 126282552114368 := fork 1 4 0 0 n1425 n1427 (by decide +kernel)
theorem n1429 : No 3 7 125999151379648 := fork 1 5 46765029871211328 3523549111522054 c355 c163 (by decide +kernel)
theorem n1430 : No 3 7 125999151381696 := fork 1 4 0 56972578078802448 n1429 n1418 (by decide +kernel)
theorem n1431 : No 3 7 125457985502400 := fork 1 5 56376522515485728 56376522515485728 n1035 n1049 (by decide +kernel)
theorem n1432 : No 3 7 126007741316288 := fork 4 5 0 0 n1430 n1431 (by decide +kernel)
theorem n1433 : No 3 7 126282619223232 := fork 3 5 0 0 n1428 n1432 (by decide +kernel)
theorem n1434 : No 3 7 126284766706880 := fork 3 4 0 0 n1424 n1433 (by decide +kernel)
theorem n1435 : No 3 7 126284770901184 := fork 1 3 0 0 n1415 n1434 (by decide +kernel)
theorem n1436 : No 3 7 126422209854656 := fork 2 5 54791293037125968 0 n755 n1435 (by decide +kernel)
theorem n1437 : No 3 7 126422209822400 := fork 2 5 57005434578678048 56902355363504448 n565 n755 (by decide +kernel)
theorem n1438 : No 3 7 126422209855168 := fork 1 2 0 0 n1436 n1437 (by decide +kernel)
theorem n1439 : No 3 7 126421035180224 := fork 4 5 783284795810134 47365595165176848 c51 c210 (by decide +kernel)
theorem n1440 : No 3 7 126146224382144 := fork 4 5 46870814932620048 46870814932620048 c210 c211 (by decide +kernel)
theorem n1441 : No 3 7 126421102289088 := fork 3 5 0 0 n1439 n1440 (by decide +kernel)
theorem n1442 : No 3 7 126418988359872 := fork 4 5 54788973754659408 56337481261723968 n743 n949 (by decide +kernel)
theorem n1443 : No 3 7 126421135843520 := fork 3 4 0 0 n1441 n1442 (by decide +kernel)
theorem n1444 : No 3 7 126421135847616 := fork 1 5 0 56337481261723968 n1443 n922 (by decide +kernel)
theorem n1445 : No 3 7 126421030986944 := fork 4 5 1904915505107734 47328228949693248 c55 c198 (by decide +kernel)
theorem n1446 : No 3 7 126146220188864 := fork 4 5 46938718398992688 47329903970169408 c114 c350 (by decide +kernel)
theorem n1447 : No 3 7 126421098095808 := fork 3 5 0 0 n1445 n1446 (by decide +kernel)
theorem n1448 : No 3 7 126410394232000 := fork 3 5 2469789604065814 46765287585960768 c47 c192 (by decide +kernel)
theorem n1449 : No 3 7 126418984166592 := fork 4 5 0 56968454910133008 n1448 n1402 (by decide +kernel)
theorem n1450 : No 3 7 126421131650240 := fork 3 4 0 0 n1447 n1449 (by decide +kernel)
theorem n1451 : No 3 7 126421131654336 := fork 1 5 0 56337481261723968 n1450 n885 (by decide +kernel)
theorem n1452 : No 3 7 126421135848640 := fork 1 3 0 0 n1444 n1451 (by decide +kernel)
theorem n1453 : No 3 7 126411975485632 := fork 3 5 2469789604065814 46765287585960768 c55 c183 (by decide +kernel)
theorem n1454 : No 3 7 126343256012992 := fork 3 5 45676771074454608 45718002777277008 c201 c124 (by decide +kernel)
theorem n1455 : No 3 7 126411975489728 := fork 1 5 0 0 n1453 n1454 (by decide +kernel)
theorem n1456 : No 3 7 126137093389504 := fork 1 5 45718002777277008 11899773868127328 c123 c199 (by decide +kernel)
theorem n1457 : No 3 7 126411971296448 := fork 3 5 55347791949600048 0 n641 n1456 (by decide +kernel)
theorem n1458 : No 3 7 126411975490752 := fork 1 3 0 0 n1455 n1457 (by decide +kernel)
theorem n1459 : No 3 7 125870809606336 := fork 3 5 47501402064622128 46769153039880768 c114 c353 (by decide +kernel)
theorem n1460 : No 3 7 125802090133696 := fork 3 5 3488244479181574 10876970338505568 c170 c350 (by decide +kernel)
theorem n1461 : No 3 7 125870809610432 := fork 1 5 0 0 n1459 n1460 (by decide +kernel)
theorem n1462 : No 3 7 125595927510208 := fork 1 5 3525320783442454 10355647257322848 c170 c114 (by decide +kernel)
theorem n1463 : No 3 7 125870805417152 := fork 3 5 54716689451991888 0 n1456 n1462 (by decide +kernel)
theorem n1464 : No 3 7 125870809611456 := fork 1 3 0 0 n1461 n1463 (by decide +kernel)
theorem n1465 : No 3 7 126420565425344 := fork 4 5 0 0 n1458 n1464 (by decide +kernel)
theorem n1466 : No 3 7 126418451496128 := fork 4 5 54788973754659408 56900036081037888 n480 n737 (by decide +kernel)
theorem n1467 : No 3 7 126420598979776 := fork 3 4 0 0 n1465 n1466 (by decide +kernel)
theorem n1468 : No 3 7 126421135850688 := fork 1 4 0 0 n1452 n1467 (by decide +kernel)
theorem n1469 : No 3 7 126283697418432 := fork 1 5 56473545827754288 57001311410069808 n1073 n1189 (by decide +kernel)
theorem n1470 : No 3 7 126283659666624 := fork 3 5 55320991352755488 57001311410069808 n619 n1025 (by decide +kernel)
theorem n1471 : No 3 7 126272955802816 := fork 3 5 46204536655787328 46280815291745568 c190 c152 (by decide +kernel)
theorem n1472 : No 3 7 126281545737408 := fork 4 5 0 56968454910133008 n1471 n1403 (by decide +kernel)
theorem n1473 : No 3 7 126283693221056 := fork 3 4 0 0 n1470 n1472 (by decide +kernel)
theorem n1474 : No 3 7 126283693225152 := fork 1 5 0 57001311410069808 n1473 n1161 (by decide +kernel)
theorem n1475 : No 3 7 126283697419456 := fork 1 3 0 0 n1469 n1474 (by decide +kernel)
theorem n1476 : No 3 7 126274537056448 := fork 3 5 46204536655787328 46280815291745568 c198 c127 (by decide +kernel)
theorem n1477 : No 3 7 126274537060544 := fork 1 5 0 56902355363504448 n1476 n1015 (by decide +kernel)
theorem n1478 : No 3 7 126274465758400 := fork 1 5 46210721425466688 10322661892760928 c133 c133 (by decide +kernel)
theorem n1479 : No 3 7 125999654960320 := fork 1 5 11905958637806688 10316477123081568 c142 c198 (by decide +kernel)
theorem n1480 : No 3 7 126274532867264 := fork 3 5 0 0 n1478 n1479 (by decide +kernel)
theorem n1481 : No 3 7 126274537061568 := fork 1 3 0 0 n1477 n1480 (by decide +kernel)
theorem n1482 : No 3 7 125733304072384 := fork 1 5 46206340525401408 10316219408332128 c350 c353 (by decide +kernel)
theorem n1483 : No 3 7 125733299879104 := fork 1 5 11906087486887008 10318667556525408 c124 c183 (by decide +kernel)
theorem n1484 : No 3 7 125733304073408 := fork 1 3 0 0 n1482 n1483 (by decide +kernel)
theorem n1485 : No 3 7 125458493275328 := fork 1 5 56902355363504448 54716689451991888 n1108 n1440 (by decide +kernel)
theorem n1486 : No 3 7 125733371182272 := fork 3 5 0 0 n1484 n1485 (by decide +kernel)
theorem n1487 : No 3 7 126283126996160 := fork 4 5 0 0 n1481 n1486 (by decide +kernel)
theorem n1488 : No 3 7 126281013066944 := fork 4 5 56968068363010848 56900036081037888 n561 n752 (by decide +kernel)
theorem n1489 : No 3 7 126283160550592 := fork 3 4 0 0 n1487 n1488 (by decide +kernel)
theorem n1490 : No 3 7 126283697421504 := fork 1 4 0 0 n1475 n1489 (by decide +kernel)
theorem n1491 : No 3 7 126421136374976 := fork 2 5 0 0 n1468 n1490 (by decide +kernel)
theorem n1492 : No 3 7 126421102262976 := fork 3 5 56937531145659408 56937531145659408 n1458 n1481 (by decide +kernel)
theorem n1493 : No 3 7 126421030958784 := fork 4 5 56473545827754288 56968454910133008 n641 n1478 (by decide +kernel)
theorem n1494 : No 3 7 126420494089920 := fork 4 5 56473545827754288 56341604431372608 n674 n641 (by decide +kernel)
theorem n1495 : No 3 7 126421030960832 := fork 1 4 0 0 n1493 n1494 (by decide +kernel)
theorem n1496 : No 3 7 126421098069696 := fork 3 5 0 54685765687518288 n1495 n1458 (by decide +kernel)
theorem n1497 : No 3 7 126421102264000 := fork 1 3 0 0 n1492 n1496 (by decide +kernel)
theorem n1498 : No 3 7 126418988332736 := fork 4 5 56477668996362528 56968454910133008 n693 n1420 (by decide +kernel)
theorem n1499 : No 3 7 126418451463872 := fork 4 5 56966006778708528 56337481261723968 n450 n693 (by decide +kernel)
theorem n1500 : No 3 7 126418988334784 := fork 1 4 0 0 n1498 n1499 (by decide +kernel)
theorem n1501 : No 3 7 126421135818432 := fork 3 4 0 0 n1497 n1500 (by decide +kernel)
theorem n1502 : No 3 7 126421136342720 := fork 2 5 0 54753797969556048 n1501 n1468 (by decide +kernel)
theorem n1503 : No 3 7 126421136375488 := fork 1 2 0 0 n1491 n1502 (by decide +kernel)
theorem n1504 : No 3 7 126422210117312 := fork 2 4 0 0 n1438 n1503 (by decide +kernel)
theorem n1505 : No 3 7 126422210248384 := fork 2 3 0 57003501843391248 n1504 n1504 (by decide +kernel)
theorem n1506 : No 3 7 267159698603712 := fork 5 6 0 0 n1394 n1505 (by decide +kernel)
theorem n1507 : No 3 7 55933206587584 := fork 1 4 56902355363504448 56900293779140928 n967 n935 (by decide +kernel)
theorem n1508 : No 3 7 55864386449600 := fork 4 5 38883593083560768 3454848423965734 c349 c50 (by decide +kernel)
theorem n1509 : No 3 7 55862272520384 := fork 4 5 47395874667840048 37896094201827888 c323 c307 (by decide +kernel)
theorem n1510 : No 3 7 55864420004032 := fork 3 4 0 0 n1508 n1509 (by decide +kernel)
theorem n1511 : No 3 7 55581019271360 := fork 3 4 3450982954439734 3450991007564854 c186 c84 (by decide +kernel)
theorem n1512 : No 3 7 55589609205952 := fork 4 5 0 54791293037125968 n1511 n965 (by decide +kernel)
theorem n1513 : No 3 7 55864487112896 := fork 3 5 0 0 n1510 n1512 (by decide +kernel)
theorem n1514 : No 3 7 55863883135168 := fork 3 4 55215850553218368 56368276177228848 n895 n1169 (by decide +kernel)
theorem n1515 : No 3 7 55580482402496 := fork 3 4 3558579940492054 3562703109161494 c221 c82 (by decide +kernel)
theorem n1516 : No 3 7 55589072337088 := fork 4 5 0 54791293037125968 n1515 n964 (by decide +kernel)
theorem n1517 : No 3 7 55863950244032 := fork 3 5 0 0 n1514 n1516 (by decide +kernel)
theorem n1518 : No 3 7 55864487114944 := fork 1 4 0 0 n1513 n1517 (by decide +kernel)
theorem n1519 : No 3 7 55933206591680 := fork 1 5 0 0 n1507 n1518 (by decide +kernel)
theorem n1520 : No 3 7 55933101731008 := fork 1 4 55320991352755488 55320991352755488 n656 n663 (by decide +kernel)
theorem n1521 : No 3 7 55933101735104 := fork 1 5 0 54753797969556048 n1520 n1520 (by decide +kernel)
theorem n1522 : No 3 7 55862268327104 := fork 4 5 45746607226106448 3459486990738454 c333 c192 (by decide +kernel)
theorem n1523 : No 3 7 55930987803840 := fork 1 5 56376522515485728 0 n806 n1522 (by decide +kernel)
theorem n1524 : No 3 7 55921861000384 := fork 1 5 3492335434547734 3492367647851014 c210 c210 (by decide +kernel)
theorem n1525 : No 3 7 55380695121088 := fork 1 5 11969610019779168 3560528781849094 c333 c198 (by decide +kernel)
theorem n1526 : No 3 7 55930450934976 := fork 4 5 0 0 n1524 n1525 (by decide +kernel)
theorem n1527 : No 3 7 55930987805888 := fork 1 4 0 0 n1523 n1526 (by decide +kernel)
theorem n1528 : No 3 7 55933135289536 := fork 3 4 0 0 n1521 n1527 (by decide +kernel)
theorem n1529 : No 3 7 55658290932928 := fork 1 4 56902355363504448 56902355363504448 n905 n867 (by decide +kernel)
theorem n1530 : No 3 7 55589571460288 := fork 4 5 55347791949600048 55353976702571808 n926 n950 (by decide +kernel)
theorem n1531 : No 3 7 55658290937024 := fork 1 5 0 0 n1529 n1530 (by decide +kernel)
theorem n1532 : No 3 7 55655640132800 := fork 4 5 11936624670884448 11375873738752608 c313 c323 (by decide +kernel)
theorem n1533 : No 3 7 55656177003712 := fork 1 4 56902355363504448 0 n912 n1532 (by decide +kernel)
theorem n1534 : No 3 7 55587457531072 := fork 4 5 57003244145349408 54791293037125968 n1109 n962 (by decide +kernel)
theorem n1535 : No 3 7 55656177007808 := fork 1 5 0 0 n1533 n1534 (by decide +kernel)
theorem n1536 : No 3 7 55658324491456 := fork 3 4 0 0 n1531 n1535 (by decide +kernel)
theorem n1537 : No 3 7 55933202398400 := fork 3 5 0 0 n1528 n1536 (by decide +kernel)
theorem n1538 : No 3 7 55933206592704 := fork 1 3 0 0 n1519 n1537 (by decide +kernel)
theorem n1539 : No 3 7 56070645546176 := fork 2 5 54791293037125968 0 n794 n1538 (by decide +kernel)
theorem n1540 : No 3 7 55932133109952 := fork 1 5 57001311410069808 57001311410069808 n1084 n1201 (by decide +kernel)
theorem n1541 : No 3 7 55854253275328 := fork 3 5 45678574944068688 10250248709621088 c314 c263 (by decide +kernel)
theorem n1542 : No 3 7 55854286829760 := fork 3 4 0 56902355363504448 n1541 n1082 (by decide +kernel)
theorem n1543 : No 3 7 55862876764352 := fork 4 5 0 56477797845381648 n1542 n1542 (by decide +kernel)
theorem n1544 : No 3 7 55931596241088 := fork 1 5 56473545827754288 0 n1201 n1543 (by decide +kernel)
theorem n1545 : No 3 7 55932133112000 := fork 1 4 0 0 n1540 n1544 (by decide +kernel)
theorem n1546 : No 3 7 55932028253376 := fork 1 5 55353976702571808 55353976702571808 n620 n631 (by decide +kernel)
theorem n1547 : No 3 7 55932028255424 := fork 1 4 0 56900036081037888 n1546 n1546 (by decide +kernel)
theorem n1548 : No 3 7 55657217453248 := fork 1 4 57001311410069808 56473545827754288 n1026 n1162 (by decide +kernel)
theorem n1549 : No 3 7 55588497980608 := fork 4 5 56341604431372608 55353976702571808 n1196 n944 (by decide +kernel)
theorem n1550 : No 3 7 55657217457344 := fork 1 5 0 0 n1548 n1549 (by decide +kernel)
theorem n1551 : No 3 7 55932095364288 := fork 3 5 0 0 n1547 n1550 (by decide +kernel)
theorem n1552 : No 3 7 55646513593536 := fork 1 4 54791293037125968 56937273447617568 n1197 n1061 (by decide +kernel)
theorem n1553 : No 3 7 55655103528128 := fork 4 5 0 56477797845381648 n1552 n1552 (by decide +kernel)
theorem n1554 : No 3 7 55929981435072 := fork 3 5 56477797845381648 0 n1550 n1553 (by decide +kernel)
theorem n1555 : No 3 7 55932128918720 := fork 3 4 0 0 n1551 n1554 (by decide +kernel)
theorem n1556 : No 3 7 55932133113024 := fork 1 3 0 0 n1545 n1555 (by decide +kernel)
theorem n1557 : No 3 7 56069572066496 := fork 2 5 56477797845381648 0 n1538 n1556 (by decide +kernel)
theorem n1558 : No 3 7 56070645808320 := fork 2 4 0 0 n1539 n1557 (by decide +kernel)
theorem n1559 : No 3 7 56070645513920 := fork 2 5 57005434578678048 57001311410069808 n590 n794 (by decide +kernel)
theorem n1560 : No 3 7 56070645776064 := fork 2 4 0 56900036081037888 n1559 n1539 (by decide +kernel)
theorem n1561 : No 3 7 56070645808832 := fork 1 2 0 0 n1558 n1560 (by decide +kernel)
theorem n1562 : No 3 7 56070645939904 := fork 2 3 0 57003501843391248 n1561 n1561 (by decide +kernel)
theorem n1563 : No 3 7 196808134295232 := fork 5 6 56477797845381648 0 n1505 n1562 (by decide +kernel)
theorem n1564 : No 3 7 267176878472896 := fork 4 6 0 0 n1506 n1563 (by decide +kernel)
theorem n1565 : No 3 7 161623896424128 := fork 5 6 56411827146670608 20976623500408353 n1562 n611 (by decide +kernel)
theorem n1566 : No 3 7 231992640601792 := fork 4 6 56972578078802448 0 n1563 n1565 (by decide +kernel)
theorem n1567 : No 3 7 267177012690624 := fork 3 6 0 0 n1564 n1566 (by decide +kernel)
theorem n1568 : No 3 7 144031711428288 := fork 5 6 47397887916983073 47397887916983073 n611 n66 (by decide +kernel)
theorem n1569 : No 3 7 214400455605952 := fork 4 6 56968454910133008 0 n1565 n1568 (by decide +kernel)
theorem n1570 : No 3 7 249584827694784 := fork 3 6 57003501843391248 0 n1566 n1569 (by decide +kernel)
theorem n1571 : No 3 7 267177013739200 := fork 2 6 0 0 n1567 n1570 (by decide +kernel)
theorem n1572 : No 3 7 275973106761408 := fork 1 6 0 0 n1310 n1571 (by decide +kernel)
theorem n1573 : No 3 7 280371153272512 := fork 0 6 0 0 n424 n1572 (by decide +kernel)
theorem n1574 : No 3 7 264934803955936 := fork 4 6 57005289623531538 18584815566599764 c418 c314 (by decide +kernel)
theorem n1575 : No 3 7 264932690026720 := fork 4 6 56972304274636818 38962303761530898 c418 c449 (by decide +kernel)
theorem n1576 : No 3 7 264934837510368 := fork 3 4 0 0 n1574 n1575 (by decide +kernel)
theorem n1577 : No 3 7 229733419770080 := fork 3 4 29990288878755858 18587014053168724 c449 c314 (by decide +kernel)
theorem n1578 : No 3 7 159381855461600 := fork 3 4 10146751034959204 10146887937164644 c280 c280 (by decide +kernel)
theorem n1579 : No 3 7 229750599639264 := fork 4 6 0 0 n1577 n1578 (by decide +kernel)
theorem n1580 : No 3 7 264934971728096 := fork 3 6 0 0 n1576 n1579 (by decide +kernel)
theorem n1581 : No 3 7 264916684824800 := fork 3 6 48528328761754128 9091340667327589 c91 c159 (by decide +kernel)
theorem n1582 : No 3 7 264916718379232 := fork 3 4 0 56968454910133008 n1581 n1574 (by decide +kernel)
theorem n1583 : No 3 7 194565019853024 := fork 3 4 9126258751390309 29982316328936208 c159 c227 (by decide +kernel)
theorem n1584 : No 3 7 159380781981920 := fork 3 4 779032778117974 9227421355278949 c115 c263 (by decide +kernel)
theorem n1585 : No 3 7 194565154070752 := fork 3 6 0 0 n1583 n1584 (by decide +kernel)
theorem n1586 : No 3 7 264933898248416 := fork 4 6 0 0 n1582 n1585 (by decide +kernel)
theorem n1587 : No 3 7 264934971990240 := fork 2 4 0 0 n1580 n1586 (by decide +kernel)
theorem n1588 : No 3 7 229749484347616 := fork 4 6 20944330748544528 46310055949382913 c227 c418 (by decide +kernel)
theorem n1589 : No 3 7 264933856436448 := fork 3 6 57003501843391248 0 n1575 n1588 (by decide +kernel)
theorem n1590 : No 3 7 264933889990880 := fork 3 4 0 56972578078802448 n1589 n1589 (by decide +kernel)
theorem n1591 : No 3 7 264934963732704 := fork 2 4 56972578078802448 0 n1586 n1590 (by decide +kernel)
theorem n1592 : No 3 7 264934972121312 := fork 2 3 0 0 n1587 n1591 (by decide +kernel)
theorem n1593 : No 3 7 247325439484128 := fork 2 3 56937531145659408 57003501843391248 n1583 n1577 (by decide +kernel)
theorem n1594 : No 3 7 247325473038560 := fork 3 4 0 56972578078802448 n1593 n1593 (by decide +kernel)
theorem n1595 : No 3 7 176973908336864 := fork 3 4 9223161284404069 46870806879556353 c263 c418 (by decide +kernel)
theorem n1596 : No 3 7 176972834857184 := fork 3 4 780965513343574 46804836181824513 c115 c418 (by decide +kernel)
theorem n1597 : No 3 7 176973908599008 := fork 2 4 0 0 n1595 n1596 (by decide +kernel)
theorem n1598 : No 3 7 176973900341472 := fork 3 4 57003501843391248 57003501843391248 n1578 n1584 (by decide +kernel)
theorem n1599 : No 3 7 176973908730080 := fork 2 3 0 0 n1597 n1598 (by decide +kernel)
theorem n1600 : No 3 7 247342652907744 := fork 4 6 0 0 n1594 n1599 (by decide +kernel)
theorem n1601 : No 3 7 141789670727904 := fork 2 4 45183617527460373 45183617527460373 n713 n725 (by decide +kernel)
theorem n1602 : No 3 7 141789670858976 := fork 2 3 0 57003501843391248 n1601 n1601 (by decide +kernel)
theorem n1603 : No 3 7 212158415036640 := fork 4 6 56972578078802448 0 n1599 n1602 (by decide +kernel)
theorem n1604 : No 3 7 247342787125472 := fork 3 6 0 0 n1600 n1603 (by decide +kernel)
theorem n1605 : No 3 7 264934973169888 := fork 2 6 0 0 n1592 n1604 (by decide +kernel)
theorem n1606 : No 3 7 273731066192096 := fork 1 6 2371252033765638 0 n1556 n1605 (by decide +kernel)
theorem n1607 : No 3 7 273730360101088 := fork 4 6 18584541729011284 640785801294934 c98 c366 (by decide +kernel)
theorem n1608 : No 3 7 238546122229984 := fork 4 6 48528199912735008 37906772597821458 c92 c422 (by decide +kernel)
theorem n1609 : No 3 7 273730494318816 := fork 3 6 0 0 n1607 n1608 (by decide +kernel)
theorem n1610 : No 3 7 273711200520416 := fork 3 6 37190597754623299 37190750795334979 c149 c345 (by decide +kernel)
theorem n1611 : No 3 7 203359636211936 := fork 3 6 46944903151964448 18587014053168724 c115 c328 (by decide +kernel)
theorem n1612 : No 3 7 273728380389600 := fork 4 6 0 0 n1610 n1611 (by decide +kernel)
theorem n1613 : No 3 7 273730527873248 := fork 3 4 0 0 n1609 n1612 (by decide +kernel)
theorem n1614 : No 3 7 256121129453792 := fork 3 6 56935469561295888 9087217482011749 c94 c222 (by decide +kernel)
theorem n1615 : No 3 7 256121163008224 := fork 3 4 0 56935083014173728 n1614 n1611 (by decide +kernel)
theorem n1616 : No 3 7 185769464482016 := fork 3 4 47365595165176848 29920468816520208 c213 c159 (by decide +kernel)
theorem n1617 : No 3 7 150585226610912 := fork 3 4 47398572460950273 9227421355278949 c366 c264 (by decide +kernel)
theorem n1618 : No 3 7 185769598699744 := fork 3 6 0 0 n1616 n1617 (by decide +kernel)
theorem n1619 : No 3 7 256138342877408 := fork 4 6 0 0 n1615 n1618 (by decide +kernel)
theorem n1620 : No 3 7 273730528921824 := fork 2 6 0 0 n1613 n1619 (by decide +kernel)
theorem n1621 : No 3 7 238546113972448 := fork 4 6 56968454910133008 47398580514013968 c94 c213 (by decide +kernel)
theorem n1622 : No 3 7 273730486061280 := fork 3 6 57003501843391248 0 n1607 n1621 (by decide +kernel)
theorem n1623 : No 3 7 273711192262880 := fork 3 6 11265917456822884 48524205593084688 c98 c92 (by decide +kernel)
theorem n1624 : No 3 7 203359627954400 := fork 3 6 48524205593084688 29920468816520208 c93 c162 (by decide +kernel)
theorem n1625 : No 3 7 273728372132064 := fork 4 6 0 0 n1623 n1624 (by decide +kernel)
theorem n1626 : No 3 7 273730519615712 := fork 3 4 0 0 n1622 n1625 (by decide +kernel)
theorem n1627 : No 3 7 220953928976608 := fork 4 6 9122393264177509 47365587112113153 c222 c366 (by decide +kernel)
theorem n1628 : No 3 7 256138301065440 := fork 3 6 57003501843391248 0 n1608 n1627 (by decide +kernel)
theorem n1629 : No 3 7 256138334619872 := fork 3 4 0 54190687759118629 n1628 n1628 (by decide +kernel)
theorem n1630 : No 3 7 273730520664288 := fork 2 6 0 0 n1626 n1629 (by decide +kernel)
theorem n1631 : No 3 7 273730529052896 := fork 2 3 0 0 n1620 n1630 (by decide +kernel)
theorem n1632 : No 3 7 203360543623392 := fork 2 3 57003501843391248 57003501843391248 n1624 n1611 (by decide +kernel)
theorem n1633 : No 3 7 168176304703712 := fork 2 3 29916345631204368 20948453933860368 c222 c159 (by decide +kernel)
theorem n1634 : No 3 7 150584119707872 := fork 2 3 3422112719249734 9227558257369189 c92 c264 (by decide +kernel)
theorem n1635 : No 3 7 168176305752288 := fork 2 6 0 0 n1633 n1634 (by decide +kernel)
theorem n1636 : No 3 7 203360677841120 := fork 3 6 0 0 n1632 n1635 (by decide +kernel)
theorem n1637 : No 3 7 273729422018784 := fork 4 6 56968068363010848 0 n1613 n1636 (by decide +kernel)
theorem n1638 : No 3 7 273727308089568 := fork 4 6 1762287393199158 56968068363010848 n1084 n1580 (by decide +kernel)
theorem n1639 : No 3 7 273729455573216 := fork 3 4 0 0 n1637 n1638 (by decide +kernel)
theorem n1640 : No 3 7 273730529315040 := fork 2 4 0 0 n1631 n1639 (by decide +kernel)
theorem n1641 : No 3 7 247325036439776 := fork 3 6 48486710528517168 3450846050391094 c95 c93 (by decide +kernel)
theorem n1642 : No 3 7 264917222484192 := fork 2 6 56900293779140928 0 n1624 n1641 (by decide +kernel)
theorem n1643 : No 3 7 264917222615264 := fork 2 3 0 57003501843391248 n1642 n1642 (by decide +kernel)
theorem n1644 : No 3 7 264917256169696 := fork 3 4 0 56935083014173728 n1643 n1619 (by decide +kernel)
theorem n1645 : No 3 7 264914034026720 := fork 3 6 30051991469187873 36102234283836469 c263 c305 (by decide +kernel)
theorem n1646 : No 3 7 264914034157792 := fork 2 3 0 1737934946455878 n1645 n1541 (by decide +kernel)
theorem n1647 : No 3 7 247321849161952 := fork 3 6 1762287393199158 2924892077966118 n1026 n620 (by decide +kernel)
theorem n1648 : No 3 7 264914035206368 := fork 2 6 0 0 n1646 n1647 (by decide +kernel)
theorem n1649 : No 3 7 264916182690016 := fork 3 4 56968068363010848 0 n1619 n1648 (by decide +kernel)
theorem n1650 : No 3 7 264917256431840 := fork 2 4 0 0 n1644 n1649 (by decide +kernel)
theorem n1651 : No 3 7 194564482984160 := fork 3 4 48457977197433408 36102218176664629 c95 c227 (by decide +kernel)
theorem n1652 : No 3 7 194565556725984 := fork 2 4 56902355363504448 0 n1633 n1651 (by decide +kernel)
theorem n1653 : No 3 7 194565556857056 := fork 2 3 0 57003501843391248 n1652 n1652 (by decide +kernel)
theorem n1654 : No 3 7 159381310335200 := fork 3 4 54120336194614309 3421983870227014 c94 c93 (by decide +kernel)
theorem n1655 : No 3 7 159381318723808 := fork 2 3 56902355363504448 0 n1634 n1654 (by decide +kernel)
theorem n1656 : No 3 7 159380211689696 := fork 2 3 54116341875086389 20943638151513633 c94 c91 (by decide +kernel)
theorem n1657 : No 3 7 159380245244128 := fork 3 4 0 56968068363010848 n1656 n1595 (by decide +kernel)
theorem n1658 : No 3 7 159381318985952 := fork 2 4 0 0 n1655 n1657 (by decide +kernel)
theorem n1659 : No 3 7 194565691074784 := fork 3 6 0 0 n1653 n1658 (by decide +kernel)
theorem n1660 : No 3 7 176973506078944 := fork 3 6 57003501843391248 47397887916983073 n1658 n1316 (by decide +kernel)
theorem n1661 : No 3 7 194565692123360 := fork 2 6 0 0 n1659 n1660 (by decide +kernel)
theorem n1662 : No 3 7 264934436301024 := fork 4 6 0 0 n1650 n1661 (by decide +kernel)
theorem n1663 : No 3 7 273730529323232 := fork 1 6 0 0 n1640 n1662 (by decide +kernel)
theorem n1664 : No 3 7 273731066194144 := fork 1 4 0 0 n1606 n1663 (by decide +kernel)
theorem n1665 : No 3 7 273731062000864 := fork 1 4 56972578078802448 54122784326099989 n1663 n1663 (by decide +kernel)
theorem n1666 : No 3 7 273731066195168 := fork 1 3 0 0 n1664 n1665 (by decide +kernel)
theorem n1667 : No 3 7 273731066195680 := fork 1 2 0 57005434578678048 n1666 n1666 (by decide +kernel)
theorem n1668 : No 3 7 273189194221792 := fork 4 6 1172529564689734 18588809871500884 c58 c73 (by decide +kernel)
theorem n1669 : No 3 7 238004956350688 := fork 4 6 10144560570180964 18591258035361364 c362 c85 (by decide +kernel)
theorem n1670 : No 3 7 273189328439520 := fork 3 6 0 0 n1668 n1669 (by decide +kernel)
theorem n1671 : No 3 7 273170034641120 := fork 3 6 1170596828484934 18588946773706324 c62 c124 (by decide +kernel)
theorem n1672 : No 3 7 202818470332640 := fork 3 6 18588793748661844 1175001904514374 c385 c188 (by decide +kernel)
theorem n1673 : No 3 7 273187214510304 := fork 4 6 0 0 n1671 n1672 (by decide +kernel)
theorem n1674 : No 3 7 273189361993952 := fork 3 4 0 0 n1670 n1673 (by decide +kernel)
theorem n1675 : No 3 7 255597009225952 := fork 4 6 56372657043878928 752497920581974 c215 c87 (by decide +kernel)
theorem n1676 : No 3 7 255594895296736 := fork 4 6 9153051246203749 29355594699072528 c156 c233 (by decide +kernel)
theorem n1677 : No 3 7 255597042780384 := fork 3 4 0 0 n1675 n1676 (by decide +kernel)
theorem n1678 : No 3 7 220395625040096 := fork 3 4 647228270056534 9087233589183589 c157 c350 (by decide +kernel)
theorem n1679 : No 3 7 150044060731616 := fork 3 4 3417997605606214 3424190412685894 c104 c125 (by decide +kernel)
theorem n1680 : No 3 7 220412804909280 := fork 4 6 0 0 n1678 n1679 (by decide +kernel)
theorem n1681 : No 3 7 255597176998112 := fork 3 6 0 0 n1677 n1680 (by decide +kernel)
theorem n1682 : No 3 7 273189363042528 := fork 2 6 0 0 n1674 n1681 (by decide +kernel)
theorem n1683 : No 3 7 273188120742112 := fork 4 6 9159364849181029 56372657043878928 c90 c216 (by decide +kernel)
theorem n1684 : No 3 7 238003882871008 := fork 4 6 30481219778143248 785354436121174 c157 c225 (by decide +kernel)
theorem n1685 : No 3 7 273188254959840 := fork 3 6 0 0 n1683 n1684 (by decide +kernel)
theorem n1686 : No 3 7 273168961161440 := fork 3 6 11264113571599204 11270322501517924 c105 c127 (by decide +kernel)
theorem n1687 : No 3 7 202817396852960 := fork 3 6 30481219778143248 9087233589183589 c158 c352 (by decide +kernel)
theorem n1688 : No 3 7 273186141030624 := fork 4 6 0 0 n1686 n1687 (by decide +kernel)
theorem n1689 : No 3 7 273188288514272 := fork 3 4 0 0 n1685 n1688 (by decide +kernel)
theorem n1690 : No 3 7 255578890094816 := fork 3 6 21509204895483408 19925908134712848 c160 c166 (by decide +kernel)
theorem n1691 : No 3 7 255576776165600 := fork 3 6 11270427174576484 11272899514401124 c393 c211 (by decide +kernel)
theorem n1692 : No 3 7 255578923649248 := fork 3 4 0 0 n1690 n1691 (by decide +kernel)
theorem n1693 : No 3 7 185227225123040 := fork 3 4 20383579816412688 28337172071474448 c236 c171 (by decide +kernel)
theorem n1694 : No 3 7 150042987251936 := fork 3 4 37272070366053633 3422386525503814 c363 c208 (by decide +kernel)
theorem n1695 : No 3 7 185227359340768 := fork 3 6 0 0 n1693 n1694 (by decide +kernel)
theorem n1696 : No 3 7 255596103518432 := fork 4 6 0 0 n1692 n1695 (by decide +kernel)
theorem n1697 : No 3 7 273188289562848 := fork 2 6 0 0 n1689 n1696 (by decide +kernel)
theorem n1698 : No 3 7 273189363304672 := fork 2 4 0 0 n1682 n1697 (by decide +kernel)
theorem n1699 : No 3 7 273189363435744 := fork 2 3 0 57003501843391248 n1698 n1698 (by decide +kernel)
theorem n1700 : No 3 7 273189900306656 := fork 1 4 1843486452371718 0 n1538 n1699 (by decide +kernel)
theorem n1701 : No 3 7 264393638076640 := fork 4 6 18584686701852244 647228270056534 c263 c52 (by decide +kernel)
theorem n1702 : No 3 7 264391524147424 := fork 4 6 10144544447341924 18589196435330644 c115 c336 (by decide +kernel)
theorem n1703 : No 3 7 264393671631072 := fork 3 4 0 0 n1701 n1702 (by decide +kernel)
theorem n1704 : No 3 7 229192253890784 := fork 3 4 18591258035361364 18589204488455764 c152 c142 (by decide +kernel)
theorem n1705 : No 3 7 158840689582304 := fork 3 4 10147008734041444 10147008734041444 c45 c296 (by decide +kernel)
theorem n1706 : No 3 7 229209433759968 := fork 4 6 0 0 n1704 n1705 (by decide +kernel)
theorem n1707 : No 3 7 264393805848800 := fork 3 6 0 0 n1703 n1706 (by decide +kernel)
theorem n1708 : No 3 7 264392564596960 := fork 4 6 745781615211094 37272078419117328 c94 c247 (by decide +kernel)
theorem n1709 : No 3 7 264390450667744 := fork 4 6 9087080548471909 785362489246294 c93 c171 (by decide +kernel)
theorem n1710 : No 3 7 264392598151392 := fork 3 4 0 0 n1708 n1709 (by decide +kernel)
theorem n1711 : No 3 7 229191180411104 := fork 3 4 9091477571376229 9091356774499429 c166 c353 (by decide +kernel)
theorem n1712 : No 3 7 229208360280288 := fork 4 6 0 46276386056520993 n1711 n1704 (by decide +kernel)
theorem n1713 : No 3 7 264392732369120 := fork 3 6 0 0 n1710 n1712 (by decide +kernel)
theorem n1714 : No 3 7 264393806110944 := fork 2 4 0 0 n1707 n1713 (by decide +kernel)
theorem n1715 : No 3 7 264393663373536 := fork 3 4 57003501843391248 57003501843391248 n1701 n1708 (by decide +kernel)
theorem n1716 : No 3 7 229192245633248 := fork 3 4 39517143773365008 744130770699094 c220 c165 (by decide +kernel)
theorem n1717 : No 3 7 158840681324768 := fork 3 4 54089678184256069 9223418983486309 c52 c336 (by decide +kernel)
theorem n1718 : No 3 7 229209425502432 := fork 4 6 0 0 n1716 n1717 (by decide +kernel)
theorem n1719 : No 3 7 264393797591264 := fork 3 6 0 0 n1715 n1718 (by decide +kernel)
theorem n1720 : No 3 7 264392589893856 := fork 3 4 57003501843391248 57003501843391248 n1702 n1709 (by decide +kernel)
theorem n1721 : No 3 7 229191172153568 := fork 3 4 680358558384214 19855814235018768 c240 c243 (by decide +kernel)
theorem n1722 : No 3 7 229208352022752 := fork 4 6 0 46276386056520993 n1721 n1577 (by decide +kernel)
theorem n1723 : No 3 7 264392724111584 := fork 3 6 0 0 n1720 n1722 (by decide +kernel)
theorem n1724 : No 3 7 264393797853408 := fork 2 4 0 0 n1719 n1723 (by decide +kernel)
theorem n1725 : No 3 7 264393806242016 := fork 2 3 0 0 n1714 n1724 (by decide +kernel)
theorem n1726 : No 3 7 246784306766048 := fork 3 4 39484158424527888 645174723150934 c220 c240 (by decide +kernel)
theorem n1727 : No 3 7 246783233286368 := fork 3 4 746329257095254 28300063536342288 c165 c243 (by decide +kernel)
theorem n1728 : No 3 7 246784307028192 := fork 2 4 0 0 n1726 n1727 (by decide +kernel)
theorem n1729 : No 3 7 246784298770656 := fork 3 4 57003501843391248 57003501843391248 n1704 n1711 (by decide +kernel)
theorem n1730 : No 3 7 246784307159264 := fork 2 3 0 0 n1728 n1729 (by decide +kernel)
theorem n1731 : No 3 7 176432742457568 := fork 3 4 54089807033278789 9223418983486309 c52 c314 (by decide +kernel)
theorem n1732 : No 3 7 176431668977888 := fork 3 4 9225609416814949 37799835947389953 c336 c449 (by decide +kernel)
theorem n1733 : No 3 7 176432742719712 := fork 2 4 0 0 n1731 n1732 (by decide +kernel)
theorem n1734 : No 3 7 176432734462176 := fork 3 4 57003501843391248 46804151637857313 n1705 n1704 (by decide +kernel)
theorem n1735 : No 3 7 176432742850784 := fork 2 3 0 0 n1733 n1734 (by decide +kernel)
theorem n1736 : No 3 7 246801487028448 := fork 4 6 0 0 n1730 n1735 (by decide +kernel)
theorem n1737 : No 3 7 211600069157088 := fork 2 4 38850430550553108 38850430550553108 n1686 n1691 (by decide +kernel)
theorem n1738 : No 3 7 211600069288160 := fork 2 3 0 57003501843391248 n1737 n1737 (by decide +kernel)
theorem n1739 : No 3 7 141248504848608 := fork 2 4 45183617527460373 45183617527460373 n743 n750 (by decide +kernel)
theorem n1740 : No 3 7 141248504979680 := fork 2 3 0 57003501843391248 n1739 n1739 (by decide +kernel)
theorem n1741 : No 3 7 211617249157344 := fork 4 6 0 0 n1738 n1740 (by decide +kernel)
theorem n1742 : No 3 7 246801621246176 := fork 3 6 0 0 n1736 n1741 (by decide +kernel)
theorem n1743 : No 3 7 264393807290592 := fork 2 6 0 0 n1725 n1742 (by decide +kernel)
theorem n1744 : No 3 7 264393101207776 := fork 4 6 39514953340043568 36709137055629648 c224 c239 (by decide +kernel)
theorem n1745 : No 3 7 264390987278560 := fork 4 6 30551184795525408 29462668251586848 c155 c167 (by decide +kernel)
theorem n1746 : No 3 7 264393134762208 := fork 3 4 0 0 n1744 n1745 (by decide +kernel)
theorem n1747 : No 3 7 229191717021920 := fork 3 4 29462668251586848 18063371657152069 c169 c356 (by decide +kernel)
theorem n1748 : No 3 7 158840152713440 := fork 3 4 3450982954439734 18236673606354469 c136 c150 (by decide +kernel)
theorem n1749 : No 3 7 229208896891104 := fork 4 6 0 0 n1747 n1748 (by decide +kernel)
theorem n1750 : No 3 7 264393268979936 := fork 3 6 0 0 n1746 n1749 (by decide +kernel)
theorem n1751 : No 3 7 264374982076640 := fork 3 6 54683832953156688 29451844900446768 c217 c387 (by decide +kernel)
theorem n1752 : No 3 7 264372868147424 := fork 3 6 36110327581381669 36102234283836469 c224 c308 (by decide +kernel)
theorem n1753 : No 3 7 264375015631072 := fork 3 4 0 0 n1751 n1752 (by decide +kernel)
theorem n1754 : No 3 7 194023317104864 := fork 3 4 37197217121318208 30584170145341728 c452 c119 (by decide +kernel)
theorem n1755 : No 3 7 194023451322592 := fork 3 6 0 46276386056520993 n1754 n1716 (by decide +kernel)
theorem n1756 : No 3 7 264392195500256 := fork 4 6 0 0 n1753 n1755 (by decide +kernel)
theorem n1757 : No 3 7 264393269242080 := fork 2 4 0 0 n1750 n1756 (by decide +kernel)
theorem n1758 : No 3 7 264390979021024 := fork 4 6 54716818301993808 37757968051491648 c217 c452 (by decide +kernel)
theorem n1759 : No 3 7 264393126504672 := fork 3 4 57003501843391248 0 n1744 n1758 (by decide +kernel)
theorem n1760 : No 3 7 229191708764384 := fork 3 4 36809768170828368 3562574260142374 c394 c379 (by decide +kernel)
theorem n1761 : No 3 7 158840144455904 := fork 3 4 36702388553663313 54223689218065189 c247 c171 (by decide +kernel)
theorem n1762 : No 3 7 229208888633568 := fork 4 6 0 0 n1760 n1761 (by decide +kernel)
theorem n1763 : No 3 7 264393260722400 := fork 3 6 0 0 n1759 n1762 (by decide +kernel)
theorem n1764 : No 3 7 229207781599456 := fork 4 6 21570665878464048 3494421181055014 c118 c159 (by decide +kernel)
theorem n1765 : No 3 7 264392153688288 := fork 3 6 57003501843391248 0 n1745 n1764 (by decide +kernel)
theorem n1766 : No 3 7 264372859889888 := fork 3 6 36145503363547429 19752348488390208 c224 c240 (by decide +kernel)
theorem n1767 : No 3 7 194021295581408 := fork 3 6 21576979480516128 28291124601054513 c119 c227 (by decide +kernel)
theorem n1768 : No 3 7 264390039759072 := fork 4 6 0 0 n1766 n1767 (by decide +kernel)
theorem n1769 : No 3 7 264392187242720 := fork 3 4 0 0 n1765 n1768 (by decide +kernel)
theorem n1770 : No 3 7 264393260984544 := fork 2 4 0 0 n1763 n1769 (by decide +kernel)
theorem n1771 : No 3 7 264393269373152 := fork 2 3 0 0 n1757 n1770 (by decide +kernel)
theorem n1772 : No 3 7 246783736735968 := fork 2 3 57003501843391248 57003501843391248 n1760 n1747 (by decide +kernel)
theorem n1773 : No 3 7 246781622544608 := fork 2 3 30577727694266928 20444783084643888 c118 c387 (by decide +kernel)
theorem n1774 : No 3 7 246780549064928 := fork 2 3 28196597789713728 36137418119069749 c240 c308 (by decide +kernel)
theorem n1775 : No 3 7 246781622806752 := fork 2 4 0 0 n1773 n1774 (by decide +kernel)
theorem n1776 : No 3 7 246783770290400 := fork 3 4 0 0 n1772 n1775 (by decide +kernel)
theorem n1777 : No 3 7 176432205588704 := fork 3 4 36669403204826193 3459237345821734 c247 c159 (by decide +kernel)
theorem n1778 : No 3 7 176431132109024 := fork 3 4 54225887704461349 19846875299730993 c171 c227 (by decide +kernel)
theorem n1779 : No 3 7 176432205850848 := fork 2 4 0 0 n1777 n1778 (by decide +kernel)
theorem n1780 : No 3 7 176432197593312 := fork 3 4 57003501843391248 46804151637857313 n1748 n1716 (by decide +kernel)
theorem n1781 : No 3 7 176432205981920 := fork 2 3 0 0 n1779 n1780 (by decide +kernel)
theorem n1782 : No 3 7 246800950159584 := fork 4 6 0 0 n1776 n1781 (by decide +kernel)
theorem n1783 : No 3 7 211599532157152 := fork 2 3 38850430550553108 38850430550553108 n1752 n1766 (by decide +kernel)
theorem n1784 : No 3 7 211596311193824 := fork 2 3 56297900722159924 56297908775227444 c204 c204 (by decide +kernel)
theorem n1785 : No 3 7 211598458677472 := fork 3 4 38850430550553108 0 n1774 n1784 (by decide +kernel)
theorem n1786 : No 3 7 211599532419296 := fork 2 4 0 0 n1783 n1785 (by decide +kernel)
theorem n1787 : No 3 7 211616712288480 := fork 4 6 0 47294679852855828 n1786 n961 (by decide +kernel)
theorem n1788 : No 3 7 246801084377312 := fork 3 6 0 0 n1782 n1787 (by decide +kernel)
theorem n1789 : No 3 7 264393270421728 := fork 2 6 0 0 n1771 n1788 (by decide +kernel)
theorem n1790 : No 3 7 264393807292640 := fork 1 4 0 0 n1743 n1789 (by decide +kernel)
theorem n1791 : No 3 7 273189900314848 := fork 1 6 0 0 n1700 n1790 (by decide +kernel)
theorem n1792 : No 3 7 273189726897376 := fork 4 6 28183423212348739 28183423212348739 c275 c26 (by decide +kernel)
theorem n1793 : No 3 7 273187612968160 := fork 4 6 18588793748661844 39523199678300448 c112 c153 (by decide +kernel)
theorem n1794 : No 3 7 273189760451808 := fork 3 4 0 0 n1792 n1793 (by decide +kernel)
theorem n1795 : No 3 7 238005489026272 := fork 4 6 18588809871500884 647228270056534 c327 c46 (by decide +kernel)
theorem n1796 : No 3 7 238003375097056 := fork 4 6 39523054723153938 1174993851389254 c436 c323 (by decide +kernel)
theorem n1797 : No 3 7 238005522580704 := fork 3 4 0 0 n1795 n1796 (by decide +kernel)
theorem n1798 : No 3 7 273189894669536 := fork 3 6 0 0 n1794 n1797 (by decide +kernel)
theorem n1799 : No 3 7 238004415546592 := fork 4 6 39488281594176528 37344233887507728 c156 c170 (by decide +kernel)
theorem n1800 : No 3 7 273188787635424 := fork 3 6 57003244145349408 0 n1793 n1799 (by decide +kernel)
theorem n1801 : No 3 7 273186539488480 := fork 4 6 9117746613863269 39484158424527888 c86 c225 (by decide +kernel)
theorem n1802 : No 3 7 238002301617376 := fork 4 6 55877876811322128 785362489246294 c214 c160 (by decide +kernel)
theorem n1803 : No 3 7 273186673706208 := fork 3 6 0 0 n1801 n1802 (by decide +kernel)
theorem n1804 : No 3 7 273188821189856 := fork 3 4 0 0 n1800 n1803 (by decide +kernel)
theorem n1805 : No 3 7 273189894931680 := fork 2 4 0 0 n1798 n1804 (by decide +kernel)
theorem n1806 : No 3 7 255595427972320 := fork 4 6 39484158424527888 37907046401987088 c226 c163 (by decide +kernel)
theorem n1807 : No 3 7 255597575455968 := fork 3 4 57003244145349408 0 n1795 n1806 (by decide +kernel)
theorem n1808 : No 3 7 220396157715680 := fork 3 4 9190047039369829 645174723150934 c355 c154 (by decide +kernel)
theorem n1809 : No 3 7 150044593407200 := fork 3 4 9229732586463589 3417997605606214 c53 c313 (by decide +kernel)
theorem n1810 : No 3 7 220413337584864 := fork 4 6 0 0 n1808 n1809 (by decide +kernel)
theorem n1811 : No 3 7 255597709673696 := fork 3 6 0 0 n1807 n1810 (by decide +kernel)
theorem n1812 : No 3 7 255594354492640 := fork 4 6 21544251828741648 20455735284803088 c154 c165 (by decide +kernel)
theorem n1813 : No 3 7 255596501976288 := fork 3 4 57003244145349408 0 n1796 n1812 (by decide +kernel)
theorem n1814 : No 3 7 220395084236000 := fork 3 4 37344233887507728 783558602064214 c168 c228 (by decide +kernel)
theorem n1815 : No 3 7 150043519927520 := fork 3 4 3420188038934854 37272070366053633 c333 c393 (by decide +kernel)
theorem n1816 : No 3 7 220412264105184 := fork 4 6 0 0 n1814 n1815 (by decide +kernel)
theorem n1817 : No 3 7 255596636194016 := fork 3 6 0 0 n1813 n1816 (by decide +kernel)
theorem n1818 : No 3 7 255597709935840 := fork 2 4 0 0 n1811 n1817 (by decide +kernel)
theorem n1819 : No 3 7 273189895980256 := fork 2 6 0 0 n1805 n1818 (by decide +kernel)
theorem n1820 : No 3 7 273189753504992 := fork 3 4 1170749600761158 57003244145349408 n967 n1674 (by decide +kernel)
theorem n1821 : No 3 7 238005515633888 := fork 3 4 57003244145349408 57003244145349408 n1707 n1750 (by decide +kernel)
theorem n1822 : No 3 7 273189887722720 := fork 3 6 0 0 n1820 n1821 (by decide +kernel)
theorem n1823 : No 3 7 273189896111328 := fork 2 3 0 0 n1819 n1822 (by decide +kernel)
theorem n1824 : No 3 7 273189324246240 := fork 3 6 57001311410069808 57001311410069808 n1793 n1806 (by decide +kernel)
theorem n1825 : No 3 7 273187210317024 := fork 3 6 57001311410069808 57001311410069808 n1801 n1812 (by decide +kernel)
theorem n1826 : No 3 7 273189357800672 := fork 3 4 0 0 n1824 n1825 (by decide +kernel)
theorem n1827 : No 3 7 255594891103456 := fork 4 6 55354234400613648 37757968051491648 c116 c441 (by decide +kernel)
theorem n1828 : No 3 7 255597038587104 := fork 3 4 57003244145349408 0 n1799 n1827 (by decide +kernel)
theorem n1829 : No 3 7 220395620846816 := fork 3 4 3032739025531414 27765468941149008 c387 c388 (by decide +kernel)
theorem n1830 : No 3 7 150044056538336 := fork 3 4 3494533923881494 29346655763784753 c353 c243 (by decide +kernel)
theorem n1831 : No 3 7 220412800716000 := fork 4 6 0 0 n1829 n1830 (by decide +kernel)
theorem n1832 : No 3 7 255597172804832 := fork 3 6 0 0 n1828 n1831 (by decide +kernel)
theorem n1833 : No 3 7 273189358849248 := fork 2 6 0 0 n1826 n1832 (by decide +kernel)
theorem n1834 : No 3 7 273188250766560 := fork 3 6 57003244145349408 57001311410069808 n1801 n1827 (by decide +kernel)
theorem n1835 : No 3 7 273168956968160 := fork 3 6 36211602911277589 30439601543930688 c89 c228 (by decide +kernel)
theorem n1836 : No 3 7 202817392659680 := fork 3 6 56372141646754848 27765468941149008 c364 c379 (by decide +kernel)
theorem n1837 : No 3 7 273186136837344 := fork 4 6 0 0 n1835 n1836 (by decide +kernel)
theorem n1838 : No 3 7 273188284320992 := fork 3 4 0 0 n1834 n1837 (by decide +kernel)
theorem n1839 : No 3 7 220411693681888 := fork 4 6 19888155322963488 3494421181055014 c396 c166 (by decide +kernel)
theorem n1840 : No 3 7 255596065770720 := fork 3 6 57003244145349408 0 n1802 n1839 (by decide +kernel)
theorem n1841 : No 3 7 255576771972320 := fork 3 6 21500572010104368 36242808598036789 c228 c241 (by decide +kernel)
theorem n1842 : No 3 7 185225207663840 := fork 3 6 19881970569991728 54186838396764469 c379 c240 (by decide +kernel)
theorem n1843 : No 3 7 255593951841504 := fork 4 6 0 0 n1841 n1842 (by decide +kernel)
theorem n1844 : No 3 7 255596099325152 := fork 3 4 0 0 n1840 n1843 (by decide +kernel)
theorem n1845 : No 3 7 273188285369568 := fork 2 6 0 0 n1838 n1844 (by decide +kernel)
theorem n1846 : No 3 7 273189359111392 := fork 2 4 0 0 n1833 n1845 (by decide +kernel)
theorem n1847 : No 3 7 273189317299424 := fork 3 6 1174872786076998 57003244145349408 n935 n1713 (by decide +kernel)
theorem n1848 : No 3 7 273187203370208 := fork 3 6 57003244145349408 57003244145349408 n1689 n1756 (by decide +kernel)
theorem n1849 : No 3 7 273189350853856 := fork 3 4 0 0 n1847 n1848 (by decide +kernel)
theorem n1850 : No 3 7 273189359242464 := fork 2 3 0 0 n1846 n1849 (by decide +kernel)
theorem n1851 : No 3 7 273189896113376 := fork 1 4 0 0 n1823 n1850 (by decide +kernel)
theorem n1852 : No 3 7 264393668748512 := fork 3 4 57003244145349408 57003244145349408 n1811 n1832 (by decide +kernel)
theorem n1853 : No 3 7 264393625625824 := fork 4 6 39446768049849153 27210999702512149 c307 c50 (by decide +kernel)
theorem n1854 : No 3 7 264392552146144 := fork 4 6 37368691056575793 37201702695601473 c327 c347 (by decide +kernel)
theorem n1855 : No 3 7 264393625887968 := fork 2 4 0 0 n1853 n1854 (by decide +kernel)
theorem n1856 : No 3 7 246801440892128 := fork 4 6 2432310331114278 2960075913429798 n806 n656 (by decide +kernel)
theorem n1857 : No 3 7 264393626936544 := fork 2 6 0 0 n1855 n1856 (by decide +kernel)
theorem n1858 : No 3 7 264393660490976 := fork 3 4 0 57003244145349408 n1857 n1681 (by decide +kernel)
theorem n1859 : No 3 7 264393668879584 := fork 2 3 0 0 n1852 n1858 (by decide +kernel)
theorem n1860 : No 3 7 229192249697504 := fork 3 4 18192985686550069 37906917552967968 c355 c168 (by decide +kernel)
theorem n1861 : No 3 7 229191176217824 := fork 3 4 3028487007904054 27769592109818448 c387 c396 (by decide +kernel)
theorem n1862 : No 3 7 229192249959648 := fork 2 4 0 0 n1860 n1861 (by decide +kernel)
theorem n1863 : No 3 7 229190094218464 := fork 2 4 37931270031168048 21574789047072288 c394 c118 (by decide +kernel)
theorem n1864 : No 3 7 229192241702112 := fork 3 4 57003244145349408 0 n1726 n1863 (by decide +kernel)
theorem n1865 : No 3 7 229192250090720 := fork 2 3 0 0 n1862 n1864 (by decide +kernel)
theorem n1866 : No 3 7 158840685389024 := fork 3 4 18236665553229349 3450982954439734 c53 c333 (by decide +kernel)
theorem n1867 : No 3 7 158840685651168 := fork 2 4 0 46276386056520993 n1866 n1711 (by decide +kernel)
theorem n1868 : No 3 7 158840677393632 := fork 3 4 57003244145349408 57003244145349408 n1731 n1777 (by decide +kernel)
theorem n1869 : No 3 7 158840685782240 := fork 2 3 0 0 n1867 n1868 (by decide +kernel)
theorem n1870 : No 3 7 229209429959904 := fork 4 6 0 0 n1865 n1869 (by decide +kernel)
theorem n1871 : No 3 7 211600064963808 := fork 2 4 38850430550553108 38850430550553108 n1835 n1841 (by decide +kernel)
theorem n1872 : No 3 7 211600056706272 := fork 3 4 38848111268205348 38848111268205348 n1686 n1752 (by decide +kernel)
theorem n1873 : No 3 7 211600065094880 := fork 2 3 0 0 n1871 n1872 (by decide +kernel)
theorem n1874 : No 3 7 211617244964064 := fork 4 6 0 47397887916983073 n1873 n1443 (by decide +kernel)
theorem n1875 : No 3 7 229209431008480 := fork 2 6 0 0 n1870 n1874 (by decide +kernel)
theorem n1876 : No 3 7 264393803097312 := fork 3 6 0 0 n1859 n1875 (by decide +kernel)
theorem n1877 : No 3 7 264393131879648 := fork 3 4 57003244145349408 57003244145349408 n1817 n1844 (by decide +kernel)
theorem n1878 : No 3 7 264393123622112 := fork 3 4 1174872786076998 57003244145349408 n890 n1696 (by decide +kernel)
theorem n1879 : No 3 7 264393132010720 := fork 2 3 0 0 n1877 n1878 (by decide +kernel)
theorem n1880 : No 3 7 229191712828640 := fork 3 4 1243307974935814 1346516071683334 c154 c228 (by decide +kernel)
theorem n1881 : No 3 7 229190639348960 := fork 3 4 10316219408332128 36245015137489669 c388 c241 (by decide +kernel)
theorem n1882 : No 3 7 229191713090784 := fork 2 4 0 0 n1880 n1881 (by decide +kernel)
theorem n1883 : No 3 7 229189557349600 := fork 2 4 3562848064315654 18696817325721168 c379 c240 (by decide +kernel)
theorem n1884 : No 3 7 229191704833248 := fork 3 4 57003244145349408 0 n1727 n1883 (by decide +kernel)
theorem n1885 : No 3 7 229191713221856 := fork 2 3 0 0 n1882 n1884 (by decide +kernel)
theorem n1886 : No 3 7 158840148520160 := fork 3 4 3455363821089814 37764652112171073 c313 c393 (by decide +kernel)
theorem n1887 : No 3 7 158840148782304 := fork 2 4 0 46276386056520993 n1886 n1721 (by decide +kernel)
theorem n1888 : No 3 7 158840140524768 := fork 3 4 57003244145349408 57003244145349408 n1732 n1778 (by decide +kernel)
theorem n1889 : No 3 7 158840148913376 := fork 2 3 0 0 n1887 n1888 (by decide +kernel)
theorem n1890 : No 3 7 229208893091040 := fork 4 6 0 0 n1885 n1889 (by decide +kernel)
theorem n1891 : No 3 7 211599494671584 := fork 2 3 38848111268205348 38848111268205348 n1841 n1691 (by decide +kernel)
theorem n1892 : No 3 7 211597380480224 := fork 2 3 27664402973156433 18692388090496593 c241 c240 (by decide +kernel)
theorem n1893 : No 3 7 211596307000544 := fork 2 3 19750029173610048 56302289641877524 c415 c204 (by decide +kernel)
theorem n1894 : No 3 7 211597380742368 := fork 2 4 0 0 n1892 n1893 (by decide +kernel)
theorem n1895 : No 3 7 211599528226016 := fork 3 4 0 0 n1891 n1894 (by decide +kernel)
theorem n1896 : No 3 7 211616708095200 := fork 4 6 0 46865870317965843 n1895 n1073 (by decide +kernel)
theorem n1897 : No 3 7 229208894139616 := fork 2 6 0 0 n1890 n1896 (by decide +kernel)
theorem n1898 : No 3 7 264393266228448 := fork 3 6 0 0 n1879 n1897 (by decide +kernel)
theorem n1899 : No 3 7 264393803099360 := fork 1 4 0 0 n1876 n1898 (by decide +kernel)
theorem n1900 : No 3 7 273189896121568 := fork 1 6 0 0 n1851 n1899 (by decide +kernel)
theorem n1901 : No 3 7 273189900315872 := fork 1 3 0 0 n1791 n1900 (by decide +kernel)
theorem n1902 : No 3 7 273189900316384 := fork 1 2 0 57005434578678048 n1901 n1901 (by decide +kernel)
theorem n1903 : No 3 7 273739656130272 := fork 4 5 0 0 n1667 n1902 (by decide +kernel)
theorem n1904 : No 3 7 272897337772256 := fork 3 6 46197530725262659 46197941465056579 c121 c322 (by decide +kernel)
theorem n1905 : No 3 7 272895223843040 := fork 3 6 2887920731161654 2887920731161654 c251 c13 (by decide +kernel)
theorem n1906 : No 3 7 272897371326688 := fork 3 4 0 0 n1904 n1905 (by decide +kernel)
theorem n1907 : No 3 7 202545672800480 := fork 3 4 2888170392785974 2887920731161654 c131 c298 (by decide +kernel)
theorem n1908 : No 3 7 167361434929376 := fork 3 4 46197933411931459 46197941465056579 c96 c20 (by decide +kernel)
theorem n1909 : No 3 7 202545807018208 := fork 3 6 0 0 n1907 n1908 (by decide +kernel)
theorem n1910 : No 3 7 272914551195872 := fork 4 6 0 0 n1906 n1909 (by decide +kernel)
theorem n1911 : No 3 7 272914375166176 := fork 4 6 2856843941589574 45603810569102164 c57 c71 (by decide +kernel)
theorem n1912 : No 3 7 237730137295072 := fork 4 6 9187985455063909 45612443486917204 c361 c81 (by decide +kernel)
theorem n1913 : No 3 7 272914509383904 := fork 3 6 0 0 n1911 n1912 (by decide +kernel)
theorem n1914 : No 3 7 272895215585504 := fork 3 6 2859034375033414 45603947471307604 c64 c122 (by decide +kernel)
theorem n1915 : No 3 7 202543651277024 := fork 3 6 743720030905174 2863439451062854 c360 c189 (by decide +kernel)
theorem n1916 : No 3 7 272912395454688 := fork 4 6 0 0 n1914 n1915 (by decide +kernel)
theorem n1917 : No 3 7 272914542938336 := fork 3 4 0 0 n1913 n1916 (by decide +kernel)
theorem n1918 : No 3 7 272914551326944 := fork 2 3 0 0 n1910 n1917 (by decide +kernel)
theorem n1919 : No 3 7 255305152776416 := fork 3 6 37933838959530753 2855193097077574 c362 c324 (by decide +kernel)
theorem n1920 : No 3 7 255303038847200 := fork 3 6 45608070639977044 9196884124107109 c324 c48 (by decide +kernel)
theorem n1921 : No 3 7 255305186330848 := fork 3 4 0 0 n1919 n1920 (by decide +kernel)
theorem n1922 : No 3 7 184953622022368 := fork 3 6 36106630988182533 36106630988182533 n1914 n1905 (by decide +kernel)
theorem n1923 : No 3 7 255322366200032 := fork 4 6 0 0 n1921 n1922 (by decide +kernel)
theorem n1924 : No 3 7 255322190170336 := fork 4 6 20484082082592288 9190562452222309 c381 c57 (by decide +kernel)
theorem n1925 : No 3 7 255320076241120 := fork 4 6 55811390716466208 20384956903933458 c362 c361 (by decide +kernel)
theorem n1926 : No 3 7 255322223724768 := fork 3 4 0 0 n1924 n1925 (by decide +kernel)
theorem n1927 : No 3 7 220137985853664 := fork 4 6 36106630988182533 36106630988182533 n1919 n1904 (by decide +kernel)
theorem n1928 : No 3 7 255322357942496 := fork 3 6 0 0 n1926 n1927 (by decide +kernel)
theorem n1929 : No 3 7 255322366331104 := fork 2 3 0 0 n1923 n1928 (by decide +kernel)
theorem n1930 : No 3 7 272914552375520 := fork 2 6 0 0 n1918 n1929 (by decide +kernel)
theorem n1931 : No 3 7 202544699984096 := fork 3 6 30545120837526273 29488945412006658 c385 c221 (by decide +kernel)
theorem n1932 : No 3 7 202544691726560 := fork 3 6 37372580685296928 29356971786593298 c383 c385 (by decide +kernel)
theorem n1933 : No 3 7 202544700115168 := fork 2 3 0 0 n1931 n1932 (by decide +kernel)
theorem n1934 : No 3 7 184952380901600 := fork 2 3 20384956903933458 2863576353153094 c360 c71 (by decide +kernel)
theorem n1935 : No 3 7 184952515119328 := fork 3 6 0 36106630988182533 n1934 n1907 (by decide +kernel)
theorem n1936 : No 3 7 202544701163744 := fork 2 6 0 0 n1933 n1935 (by decide +kernel)
theorem n1937 : No 3 7 202542586054880 := fork 3 6 30479158192858128 9192760938791269 c221 c49 (by decide +kernel)
theorem n1938 : No 3 7 202542577797344 := fork 3 6 28367580453627168 28301569472881953 c385 c221 (by decide +kernel)
theorem n1939 : No 3 7 202542586185952 := fork 2 3 0 0 n1937 n1938 (by decide +kernel)
theorem n1940 : No 3 7 184950266972384 := fork 2 3 9192760938791269 2859582016917574 c189 c81 (by decide +kernel)
theorem n1941 : No 3 7 184950401190112 := fork 3 6 0 36106630988182533 n1940 n1908 (by decide +kernel)
theorem n1942 : No 3 7 202542587234528 := fork 2 6 0 0 n1939 n1941 (by decide +kernel)
theorem n1943 : No 3 7 202544734718176 := fork 3 4 0 0 n1936 n1942 (by decide +kernel)
theorem n1944 : No 3 7 272913478895840 := fork 4 6 18795604272625233 0 n1918 n1943 (by decide +kernel)
theorem n1945 : No 3 7 272914552637664 := fork 2 4 0 0 n1930 n1944 (by decide +kernel)
theorem n1946 : No 3 7 272915089508576 := fork 1 4 1274102620108038 0 n794 n1945 (by decide +kernel)
theorem n1947 : No 3 7 272915085315296 := fork 1 4 56972578078802448 18797665856988753 n1945 n1699 (by decide +kernel)
theorem n1948 : No 3 7 272915089509600 := fork 1 3 0 0 n1946 n1947 (by decide +kernel)
theorem n1949 : No 3 7 264118860832992 := fork 4 6 3525739276415238 3525739276415238 n1578 n1705 (by decide +kernel)
theorem n1950 : No 3 7 158565878784224 := fork 3 4 48486292037571634 48486300090696754 c11 c11 (by decide +kernel)
theorem n1951 : No 3 7 228934622961888 := fork 4 6 3492753927520518 0 n1705 n1950 (by decide +kernel)
theorem n1952 : No 3 7 264118995050720 := fork 3 6 0 0 n1949 n1951 (by decide +kernel)
theorem n1953 : No 3 7 264100708147424 := fork 3 6 9188098181305189 9188380072018789 c92 c333 (by decide +kernel)
theorem n1954 : No 3 7 264098594218208 := fork 3 6 45603947471307604 45612451540042324 c264 c53 (by decide +kernel)
theorem n1955 : No 3 7 264100741701856 := fork 3 4 0 0 n1953 n1954 (by decide +kernel)
theorem n1956 : No 3 7 193749177393376 := fork 3 6 3525739276415238 46276386056520993 n1748 n1705 (by decide +kernel)
theorem n1957 : No 3 7 264117921571040 := fork 4 6 0 0 n1955 n1956 (by decide +kernel)
theorem n1958 : No 3 7 264118995312864 := fork 2 4 0 0 n1952 n1957 (by decide +kernel)
theorem n1959 : No 3 7 264117745541344 := fork 4 6 55316441368638738 9190562452222309 c366 c313 (by decide +kernel)
theorem n1960 : No 3 7 264115631612128 := fork 4 6 55283456019744018 37801221087974418 c366 c393 (by decide +kernel)
theorem n1961 : No 3 7 264117779095776 := fork 3 4 0 0 n1959 n1960 (by decide +kernel)
theorem n1962 : No 3 7 228933541224672 := fork 4 6 3492753927520518 46309371405415713 n1886 n1578 (by decide +kernel)
theorem n1963 : No 3 7 264117913313504 := fork 3 6 0 0 n1961 n1962 (by decide +kernel)
theorem n1964 : No 3 7 264118987055328 := fork 2 4 56972578078802448 0 n1957 n1963 (by decide +kernel)
theorem n1965 : No 3 7 264118995443936 := fork 2 3 0 0 n1958 n1964 (by decide +kernel)
theorem n1966 : No 3 7 246509495967968 := fork 3 4 9188372018893669 9188380072018789 c208 c208 (by decide +kernel)
theorem n1967 : No 3 7 246508422488288 := fork 3 4 19857191322539538 9196884124107109 c363 c125 (by decide +kernel)
theorem n1968 : No 3 7 246509496230112 := fork 2 4 0 0 n1966 n1967 (by decide +kernel)
theorem n1969 : No 3 7 246507340488928 := fork 2 4 20384956903933458 9192768991858789 c363 c104 (by decide +kernel)
theorem n1970 : No 3 7 246509487972576 := fork 3 4 3457320446272518 0 n1679 n1969 (by decide +kernel)
theorem n1971 : No 3 7 246509496361184 := fork 2 3 0 0 n1968 n1970 (by decide +kernel)
theorem n1972 : No 3 7 246526676230368 := fork 4 6 0 18691751913145938 n1971 n1910 (by decide +kernel)
theorem n1973 : No 3 7 211342438359264 := fork 4 6 18724737262040658 45183617527460373 n1910 n791 (by decide +kernel)
theorem n1974 : No 3 7 246526810448096 := fork 3 6 0 0 n1972 n1973 (by decide +kernel)
theorem n1975 : No 3 7 264118996492512 := fork 2 6 0 0 n1965 n1974 (by decide +kernel)
theorem n1976 : No 3 7 264118996494560 := fork 1 4 0 18696648209352273 n1975 n1823 (by decide +kernel)
theorem n1977 : No 3 7 264118992301280 := fork 1 4 18731695142610513 18797665856988753 n1823 n1640 (by decide +kernel)
theorem n1978 : No 3 7 264118996495584 := fork 1 3 0 0 n1976 n1977 (by decide +kernel)
theorem n1979 : No 3 7 272915089517792 := fork 1 6 0 0 n1948 n1978 (by decide +kernel)
theorem n1980 : No 3 7 272915089518304 := fork 1 2 0 57005434578678048 n1979 n1979 (by decide +kernel)
theorem n1981 : No 3 7 273464845332192 := fork 4 5 56972578078802448 0 n1902 n1980 (by decide +kernel)
theorem n1982 : No 3 7 273739723239136 := fork 3 5 0 0 n1903 n1981 (by decide +kernel)
theorem n1983 : No 3 7 273327406903008 := fork 4 5 56968454910133008 12532511179813473 n1980 n800 (by decide +kernel)
theorem n1984 : No 3 7 273602284809952 := fork 3 5 57003501843391248 0 n1981 n1983 (by decide +kernel)
theorem n1985 : No 3 7 273739723763424 := fork 2 5 0 0 n1982 n1984 (by decide +kernel)
theorem n1986 : No 3 7 273258687430368 := fork 4 5 39516588109873953 56405086729224993 n800 n205 (by decide +kernel)
theorem n1987 : No 3 7 273533565337312 := fork 3 5 57003244145349408 0 n1983 n1986 (by decide +kernel)
theorem n1988 : No 3 7 273671004290784 := fork 2 5 57005434578678048 0 n1984 n1987 (by decide +kernel)
theorem n1989 : No 3 7 273739723767520 := fork 1 5 0 0 n1985 n1988 (by decide +kernel)
theorem n1990 : No 3 7 275938747023072 := fork 5 6 0 48561314110648848 n1989 n1989 (by decide +kernel)
theorem n1991 : No 3 7 280336793534176 := fork 0 6 48561314110648848 0 n1572 n1990 (by decide +kernel)
theorem n1992 : No 3 7 280371153272544 := fork 0 5 0 0 n1573 n1991 (by decide +kernel)
theorem n1993 : No 3 7 264780051439856 := fork 3 6 54153740035441413 29454542693556993 c95 c441 (by decide +kernel)
theorem n1994 : No 3 7 264505240641776 := fork 3 6 45678140330284114 29484822243402243 c222 c163 (by decide +kernel)
theorem n1995 : No 3 7 264780118548720 := fork 3 5 0 0 n1993 n1994 (by decide +kernel)
theorem n1996 : No 3 7 126241653448944 := fork 3 6 3560786211516678 37271385822086433 n1760 n1860 (by decide +kernel)
theorem n1997 : No 3 7 266979141804272 := fork 5 6 0 0 n1995 n1996 (by decide +kernel)
theorem n1998 : No 3 7 267116580757744 := fork 2 5 9126669191299173 0 n1781 n1997 (by decide +kernel)
theorem n1999 : No 3 7 267116370649328 := fork 5 6 48492887228486658 45116012091347973 c227 c220 (by decide +kernel)
theorem n2000 : No 3 7 266841559851248 := fork 5 6 54120754686604293 46729846035993348 c95 c394 (by decide +kernel)
theorem n2001 : No 3 7 267116437758192 := fork 3 5 0 0 n1999 n2000 (by decide +kernel)
theorem n2002 : No 3 7 91194711531760 := fork 3 5 45146509009896213 29915524185154578 c239 c167 (by decide +kernel)
theorem n2003 : No 3 7 231932199887088 := fork 5 6 3494815512805638 0 n1754 n2002 (by decide +kernel)
theorem n2004 : No 3 7 267116571975920 := fork 3 6 0 0 n2001 n2003 (by decide +kernel)
theorem n2005 : No 3 7 266978932220144 := fork 5 6 27761040007782739 10915995800784994 c159 c165 (by decide +kernel)
theorem n2006 : No 3 7 231794694349040 := fork 5 6 20488712596301313 46268010870228243 c379 c222 (by decide +kernel)
theorem n2007 : No 3 7 266979066437872 := fork 3 6 0 0 n2005 n2006 (by decide +kernel)
theorem n2008 : No 3 7 266979133546736 := fork 3 5 0 56864699505979684 n2007 n2007 (by decide +kernel)
theorem n2009 : No 3 7 267116572500208 := fork 2 5 0 0 n2004 n2008 (by decide +kernel)
theorem n2010 : No 3 7 267116580888816 := fork 2 3 0 0 n1998 n2009 (by decide +kernel)
theorem n2011 : No 3 7 247325171310832 := fork 2 3 3459639730639878 9089423756035173 n1754 n1761 (by decide +kernel)
theorem n2012 : No 3 7 247050359988464 := fork 2 3 29495774412104193 20449542462060033 c379 c441 (by decide +kernel)
theorem n2013 : No 3 7 246912921559280 := fork 2 3 28359197214270723 20477760427599363 c165 c163 (by decide +kernel)
theorem n2014 : No 3 7 247050360512752 := fork 2 5 0 0 n2012 n2013 (by decide +kernel)
theorem n2015 : No 3 7 247325238419696 := fork 3 5 0 0 n2011 n2014 (by decide +kernel)
theorem n2016 : No 3 7 108786772664560 := fork 3 5 45113523661059093 46795776451564563 c239 c222 (by decide +kernel)
theorem n2017 : No 3 7 108649334235376 := fork 3 5 20943509302494738 19887978138785298 c167 c159 (by decide +kernel)
theorem n2018 : No 3 7 108786773188848 := fork 2 5 0 0 n2016 n2017 (by decide +kernel)
theorem n2019 : No 3 7 108786764931312 := fork 3 5 9089423756035173 37799151403422753 n1748 n1860 (by decide +kernel)
theorem n2020 : No 3 7 108786773319920 := fork 2 3 0 0 n2018 n2019 (by decide +kernel)
theorem n2021 : No 3 7 249524261675248 := fork 5 6 0 0 n2015 n2020 (by decide +kernel)
theorem n2022 : No 3 7 212140991635696 := fork 3 5 20943509302494738 19854992788968978 c158 c171 (by decide +kernel)
theorem n2023 : No 3 7 212141000024304 := fork 2 3 47294679852855828 0 n1687 n2022 (by decide +kernel)
theorem n2024 : No 3 7 212003494486256 := fork 2 3 28299242090292498 12491175074283619 c171 c352 (by decide +kernel)
theorem n2025 : No 3 7 212003561595120 := fork 3 5 0 36701752376312658 n2024 n1966 (by decide +kernel)
theorem n2026 : No 3 7 212141000548592 := fork 2 5 0 0 n2023 n2025 (by decide +kernel)
theorem n2027 : No 3 7 73602535317744 := fork 2 5 36211602642842133 36211602642842133 n742 n749 (by decide +kernel)
theorem n2028 : No 3 7 73602535448816 := fork 2 3 0 57003501843391248 n2027 n2027 (by decide +kernel)
theorem n2029 : No 3 7 214340023804144 := fork 5 6 0 0 n2026 n2028 (by decide +kernel)
theorem n2030 : No 3 7 249524395892976 := fork 3 6 0 0 n2021 n2029 (by decide +kernel)
theorem n2031 : No 3 7 267116581937392 := fork 2 6 0 0 n2010 n2030 (by decide +kernel)
theorem n2032 : No 3 7 275912674959600 := fork 1 6 1911518752035078 0 n1435 n2031 (by decide +kernel)
theorem n2033 : No 3 7 247256585400560 := fork 3 6 39061533897404944 56475454672274209 c455 c119 (by decide +kernel)
theorem n2034 : No 3 7 264848771444976 := fork 2 6 9126669191299173 0 n1754 n2033 (by decide +kernel)
theorem n2035 : No 3 7 264848771576048 := fork 2 3 0 57003501843391248 n2034 n2034 (by decide +kernel)
theorem n2036 : No 3 7 264848838684912 := fork 3 5 0 19751672029926978 n2035 n2004 (by decide +kernel)
theorem n2037 : No 3 7 264711400255728 := fork 3 5 28195921331250498 39516588109873953 n2004 n1400 (by decide +kernel)
theorem n2038 : No 3 7 264848839209200 := fork 2 5 0 0 n2036 n2037 (by decide +kernel)
theorem n2039 : No 3 7 267047862464752 := fork 5 6 0 48561314110648848 n2038 n2038 (by decide +kernel)
theorem n2040 : No 3 7 275843955486960 := fork 1 6 48561314110648848 0 n2031 n2039 (by decide +kernel)
theorem n2041 : No 3 7 275912674963696 := fork 1 5 0 0 n2032 n2040 (by decide +kernel)
theorem n2042 : No 3 7 267116375237872 := fork 2 5 9126669191299173 18061438638687813 n1774 n1773 (by decide +kernel)
theorem n2043 : No 3 7 247325166986480 := fork 2 5 28150300959466804 27244258871369749 c379 c217 (by decide +kernel)
theorem n2044 : No 3 7 108786701886704 := fork 2 5 55877321416266529 55776070247600194 c356 c155 (by decide +kernel)
theorem n2045 : No 3 7 249524190242032 := fork 5 6 0 0 n2043 n2044 (by decide +kernel)
theorem n2046 : No 3 7 267116376286448 := fork 2 6 0 0 n2042 n2045 (by decide +kernel)
theorem n2047 : No 3 7 249249378919664 := fork 5 6 11475192222384993 56405086997660449 c453 c396 (by decide +kernel)
theorem n2048 : No 3 7 266841564964080 := fork 2 6 9126669191299173 0 n1773 n2047 (by decide +kernel)
theorem n2049 : No 3 7 266841565488368 := fork 2 5 0 56860447488348724 n2048 n2048 (by decide +kernel)
theorem n2050 : No 3 7 267116443395312 := fork 3 5 0 0 n2046 n2049 (by decide +kernel)
theorem n2051 : No 3 7 267116435137776 := fork 3 5 1348561282401558 48558994828301088 n1406 n1997 (by decide +kernel)
theorem n2052 : No 3 7 267116443526384 := fork 2 3 0 0 n2050 n2051 (by decide +kernel)
theorem n2053 : No 3 7 229595742266608 := fork 3 5 29487391171764273 45740527448228179 c453 c118 (by decide +kernel)
theorem n2054 : No 3 7 229733181220080 := fork 2 5 9124607591268453 0 n1760 n2053 (by decide +kernel)
theorem n2055 : No 3 7 229733105853680 := fork 2 5 45249612451217973 20488438792128033 c119 c379 (by decide +kernel)
theorem n2056 : No 3 7 229458295055600 := fork 2 5 39059214615057184 45746333690376274 c455 c394 (by decide +kernel)
theorem n2057 : No 3 7 229733172962544 := fork 3 5 0 0 n2055 n2056 (by decide +kernel)
theorem n2058 : No 3 7 229733181351152 := fork 2 3 0 0 n2054 n2057 (by decide +kernel)
theorem n2059 : No 3 7 91194716120304 := fork 2 5 9124607591268453 37271385822086433 n1747 n1861 (by decide +kernel)
theorem n2060 : No 3 7 90919829955824 := fork 2 5 55312447317484849 56402791875559474 c452 c95 (by decide +kernel)
theorem n2061 : No 3 7 91194707862768 := fork 3 5 57003244145349408 0 n2016 n2060 (by decide +kernel)
theorem n2062 : No 3 7 91194716251376 := fork 2 3 0 0 n2059 n2061 (by decide +kernel)
theorem n2063 : No 3 7 231932204606704 := fork 5 6 0 0 n2058 n2062 (by decide +kernel)
theorem n2064 : No 3 7 212140929246448 := fork 2 3 47292360570508068 47292360570508068 n1836 n1687 (by decide +kernel)
theorem n2065 : No 3 7 211866118448368 := fork 2 5 37203490489378113 36668767027475538 n2055 n1726 (by decide +kernel)
theorem n2066 : No 3 7 212140996355312 := fork 3 5 0 0 n2064 n2065 (by decide +kernel)
theorem n2067 : No 3 7 214340019610864 := fork 5 6 0 37722743934178068 n2066 n922 (by decide +kernel)
theorem n2068 : No 3 7 231932205655280 := fork 2 6 0 0 n2063 n2067 (by decide +kernel)
theorem n2069 : No 3 7 267116577744112 := fork 3 6 0 0 n2052 n2068 (by decide +kernel)
theorem n2070 : No 3 7 275912670766320 := fork 1 6 27105882791830533 0 n1789 n2069 (by decide +kernel)
theorem n2071 : No 3 7 275912670770416 := fork 1 5 0 56862766770692884 n2070 n2070 (by decide +kernel)
theorem n2072 : No 3 7 275912674964720 := fork 1 3 0 0 n2041 n2071 (by decide +kernel)
theorem n2073 : No 3 7 275912674965232 := fork 1 2 0 57005434578678048 n2072 n2072 (by decide +kernel)
theorem n2074 : No 3 7 275910561023216 := fork 1 3 1245369306531078 27105882791830533 n755 n1699 (by decide +kernel)
theorem n2075 : No 3 7 267114466435312 := fork 2 3 9126669191299173 10709965935300708 n1735 n2020 (by decide +kernel)
theorem n2076 : No 3 7 264777937510640 := fork 3 6 36662832173290579 30047763610821123 c162 c170 (by decide +kernel)
theorem n2077 : No 3 7 264503126712560 := fork 3 6 47327431948043074 11435764659585379 c328 c46 (by decide +kernel)
theorem n2078 : No 3 7 264778004619504 := fork 3 5 0 0 n2076 n2077 (by decide +kernel)
theorem n2079 : No 3 7 126239539519728 := fork 3 6 3560786211516678 37271385822086433 n1747 n1866 (by decide +kernel)
theorem n2080 : No 3 7 266977027875056 := fork 5 6 0 0 n2078 n2079 (by decide +kernel)
theorem n2081 : No 3 7 264777929253104 := fork 3 6 11441538672701794 11272907567468644 c213 c160 (by decide +kernel)
theorem n2082 : No 3 7 264503118455024 := fork 3 6 38879574889988419 11963530241900899 c422 c323 (by decide +kernel)
theorem n2083 : No 3 7 264777996361968 := fork 3 5 0 0 n2081 n2082 (by decide +kernel)
theorem n2084 : No 3 7 126239531262192 := fork 3 6 3560786211516678 37166116173653268 n1880 n1634 (by decide +kernel)
theorem n2085 : No 3 7 266977019617520 := fork 5 6 0 0 n2083 n2084 (by decide +kernel)
theorem n2086 : No 3 7 266977028006128 := fork 2 3 0 0 n2080 n2085 (by decide +kernel)
theorem n2087 : No 3 7 267114466959600 := fork 2 5 0 0 n2075 n2086 (by decide +kernel)
theorem n2088 : No 3 7 247323115577584 := fork 3 5 11365396984971619 11272907567468644 c233 c225 (by decide +kernel)
theorem n2089 : No 3 7 247323123966192 := fork 2 3 9229748424220773 0 n2024 n2088 (by decide +kernel)
theorem n2090 : No 3 7 247185618428144 := fork 2 3 11272899514401124 11470819677245539 c236 c87 (by decide +kernel)
theorem n2091 : No 3 7 246910807630064 := fork 2 3 11963530241900899 47323832245358659 c188 c85 (by decide +kernel)
theorem n2092 : No 3 7 247185685537008 := fork 3 5 0 0 n2090 n2091 (by decide +kernel)
theorem n2093 : No 3 7 247323124490480 := fork 2 5 0 0 n2089 n2092 (by decide +kernel)
theorem n2094 : No 3 7 247323258708208 := fork 3 6 0 47294679852855828 n2093 n1942 (by decide +kernel)
theorem n2095 : No 3 7 108784793608432 := fork 3 6 18693950402479698 36145631944131093 n1917 n784 (by decide +kernel)
theorem n2096 : No 3 7 249522281963760 := fork 5 6 0 0 n2094 n2095 (by decide +kernel)
theorem n2097 : No 3 7 267114468008176 := fork 2 6 0 0 n2087 n2096 (by decide +kernel)
theorem n2098 : No 3 7 267114468009200 := fork 1 3 0 18766878981760593 n2097 n1850 (by decide +kernel)
theorem n2099 : No 3 7 275910561031408 := fork 1 6 0 0 n2074 n2098 (by decide +kernel)
theorem n2100 : No 3 7 264846724755696 := fork 3 5 18696140867257938 18696140867257938 n1763 n1719 (by decide +kernel)
theorem n2101 : No 3 7 264709209780464 := fork 3 6 55171751974282548 38879582943055939 c160 c215 (by decide +kernel)
theorem n2102 : No 3 7 264709218169072 := fork 2 3 9196763059658853 0 n2090 n2101 (by decide +kernel)
theorem n2103 : No 3 7 247117033173232 := fork 3 6 18683771344668243 18683771344668243 n1683 n1668 (by decide +kernel)
theorem n2104 : No 3 7 264709219217648 := fork 2 6 0 0 n2102 n2103 (by decide +kernel)
theorem n2105 : No 3 7 264709286326512 := fork 3 5 0 39516588109873953 n2104 n1513 (by decide +kernel)
theorem n2106 : No 3 7 264846725279984 := fork 2 5 0 0 n2100 n2105 (by decide +kernel)
theorem n2107 : No 3 7 267045748535536 := fork 5 6 0 48561314110648848 n2106 n2106 (by decide +kernel)
theorem n2108 : No 3 7 267045748536560 := fork 1 3 0 20385633631815169 n2107 n1662 (by decide +kernel)
theorem n2109 : No 3 7 275841841558768 := fork 1 6 48561314110648848 0 n2098 n2108 (by decide +kernel)
theorem n2110 : No 3 7 275910561035504 := fork 1 5 0 0 n2099 n2109 (by decide +kernel)
theorem n2111 : No 3 7 275910561036016 := fork 1 2 0 57005434578678048 n2110 n2110 (by decide +kernel)
theorem n2112 : No 3 7 275912708519664 := fork 3 4 0 0 n2073 n2111 (by decide +kernel)
theorem n2113 : No 3 7 275911635039984 := fork 3 4 57003501843391248 12567695018963553 n2111 n975 (by decide +kernel)
theorem n2114 : No 3 7 275912708781808 := fork 2 4 0 0 n2112 n2113 (by decide +kernel)
theorem n2115 : No 3 7 275911098171120 := fork 3 4 30579757066248993 56968036150690593 n975 n249 (by decide +kernel)
theorem n2116 : No 3 7 275912171912944 := fork 2 4 57005434578678048 0 n2113 n2115 (by decide +kernel)
theorem n2117 : No 3 7 275912708783856 := fork 1 4 0 0 n2114 n2116 (by decide +kernel)
theorem n2118 : No 3 7 205558996714736 := fork 1 3 1911518752035078 27105882791830533 n1468 n1850 (by decide +kernel)
theorem n2119 : No 3 7 203291185303792 := fork 2 3 3033020614455558 3033020614455558 n1711 n1861 (by decide +kernel)
theorem n2120 : No 3 7 185698866090224 := fork 2 3 30580167772627713 20449542462060033 c387 c388 (by decide +kernel)
theorem n2121 : No 3 7 150514628219120 := fork 2 3 54751325947429714 54615655984599124 c308 c241 (by decide +kernel)
theorem n2122 : No 3 7 185699000307952 := fork 3 6 0 0 n2120 n2121 (by decide +kernel)
theorem n2123 : No 3 7 203291186352368 := fork 2 6 0 0 n2119 n2122 (by decide +kernel)
theorem n2124 : No 3 7 203291253461232 := fork 3 5 0 21433924853970498 n2123 n2080 (by decide +kernel)
theorem n2125 : No 3 7 203153746743536 := fork 3 6 55811221601080338 11831588846502244 c157 c90 (by decide +kernel)
theorem n2126 : No 3 7 203153746874608 := fork 2 3 0 29286877920322068 n2125 n1690 (by decide +kernel)
theorem n2127 : No 3 7 185561427661040 := fork 2 3 11835712031818084 12033503345582179 c156 c350 (by decide +kernel)
theorem n2128 : No 3 7 185561561878768 := fork 3 6 0 29278631566336788 n2127 n1671 (by decide +kernel)
theorem n2129 : No 3 7 203153747923184 := fork 2 6 0 0 n2126 n2128 (by decide +kernel)
theorem n2130 : No 3 7 202878936076528 := fork 2 3 37766303003857473 37766303003857473 n1448 n1471 (by decide +kernel)
theorem n2131 : No 3 7 185286751080688 := fork 3 6 37757283538981698 36701752376312658 n829 n687 (by decide +kernel)
theorem n2132 : No 3 7 202878937125104 := fork 2 6 0 0 n2130 n2131 (by decide +kernel)
theorem n2133 : No 3 7 203153815032048 := fork 3 5 0 0 n2129 n2132 (by decide +kernel)
theorem n2134 : No 3 7 203291253985520 := fork 2 5 0 0 n2124 n2133 (by decide +kernel)
theorem n2135 : No 3 7 64752653095152 := fork 2 3 9124349876519013 10709965935300708 n1777 n2060 (by decide +kernel)
theorem n2136 : No 3 7 64615214665968 := fork 3 5 47505782931272208 47503721346966288 n2012 n2024 (by decide +kernel)
theorem n2137 : No 3 7 64752653619440 := fork 2 5 0 0 n2135 n2136 (by decide +kernel)
theorem n2138 : No 3 7 29568415224048 := fork 2 3 9124349876519013 10707646620520548 n1731 n2016 (by decide +kernel)
theorem n2139 : No 3 7 29430909686000 := fork 2 3 54751325947429714 12396471046508644 c352 c225 (by decide +kernel)
theorem n2140 : No 3 7 29430976794864 := fork 3 5 0 18724729193248338 n2139 n1937 (by decide +kernel)
theorem n2141 : No 3 7 29568415748336 := fork 2 5 0 0 n2138 n2140 (by decide +kernel)
theorem n2142 : No 3 7 64752787837168 := fork 3 6 0 0 n2137 n2141 (by decide +kernel)
theorem n2143 : No 3 7 47160467968240 := fork 3 5 12530063316882274 12561389738656099 c213 c87 (by decide +kernel)
theorem n2144 : No 3 7 47160459710704 := fork 3 5 54712268587417939 12396471046508644 c162 c236 (by decide +kernel)
theorem n2145 : No 3 7 47160468099312 := fork 2 3 0 0 n2143 n2144 (by decide +kernel)
theorem n2146 : No 3 7 47022962561264 := fork 2 3 12396462993441124 20442584598259203 c160 c170 (by decide +kernel)
theorem n2147 : No 3 7 47023029670128 := fork 3 5 0 39411318461440788 n2146 n1940 (by decide +kernel)
theorem n2148 : No 3 7 47160468623600 := fork 2 5 0 0 n2145 n2147 (by decide +kernel)
theorem n2149 : No 3 7 47160602841328 := fork 3 6 0 11969561684619873 n2148 n928 (by decide +kernel)
theorem n2150 : No 3 7 64752788885744 := fork 2 6 0 0 n2142 n2149 (by decide +kernel)
theorem n2151 : No 3 7 205490277241072 := fork 5 6 0 0 n2134 n2150 (by decide +kernel)
theorem n2152 : No 3 7 205490277242096 := fork 1 3 0 21540120874464769 n2151 n2069 (by decide +kernel)
theorem n2153 : No 3 7 205558996718832 := fork 1 5 0 0 n2118 n2152 (by decide +kernel)
theorem n2154 : No 3 7 205558996682480 := fork 1 3 18133867909170693 28194536458118464 n1876 n2069 (by decide +kernel)
theorem n2155 : No 3 7 203291176882928 := fork 3 6 56306154845048868 29839406660673588 c388 c116 (by decide +kernel)
theorem n2156 : No 3 7 203016366084848 := fork 3 6 55767823641890883 46315967183324449 c154 c86 (by decide +kernel)
theorem n2157 : No 3 7 203291243991792 := fork 3 5 0 0 n2155 n2156 (by decide +kernel)
theorem n2158 : No 3 7 64752778892016 := fork 3 6 27068379641831493 46169095105819908 n1751 n2125 (by decide +kernel)
theorem n2159 : No 3 7 205490267247344 := fork 5 6 0 0 n2157 n2158 (by decide +kernel)
theorem n2160 : No 3 7 205490275635952 := fork 2 3 1911510698971158 0 n1450 n2159 (by decide +kernel)
theorem n2161 : No 3 7 185699000144624 := fork 3 6 30050203689181233 21533018071238179 c388 c350 (by decide +kernel)
theorem n2162 : No 3 7 185424189346544 := fork 3 6 46205930087580994 56937249556857889 c350 c48 (by decide +kernel)
theorem n2163 : No 3 7 185699067253488 := fork 3 5 0 0 n2161 n2162 (by decide +kernel)
theorem n2164 : No 3 7 47160602153712 := fork 3 6 46169352820569348 10876406607205218 n2156 n1445 (by decide +kernel)
theorem n2165 : No 3 7 187898090509040 := fork 5 6 0 0 n2163 n2164 (by decide +kernel)
theorem n2166 : No 3 7 185698991887088 := fork 3 6 47503721615401744 54782636262031699 c454 c388 (by decide +kernel)
theorem n2167 : No 3 7 185424181089008 := fork 3 6 47360417296876594 56860713239576884 c388 c350 (by decide +kernel)
theorem n2168 : No 3 7 185699058995952 := fork 3 5 0 0 n2166 n2167 (by decide +kernel)
theorem n2169 : No 3 7 47160593896176 := fork 3 6 46169352820569348 10876406607205218 n2155 n1446 (by decide +kernel)
theorem n2170 : No 3 7 187898082251504 := fork 5 6 0 0 n2168 n2169 (by decide +kernel)
theorem n2171 : No 3 7 187898090640112 := fork 2 3 0 0 n2165 n2170 (by decide +kernel)
theorem n2172 : No 3 7 205490276684528 := fork 2 6 0 0 n2160 n2171 (by decide +kernel)
theorem n2173 : No 3 7 64615281611504 := fork 3 6 30584154039214113 55312076877595954 c379 c352 (by decide +kernel)
theorem n2174 : No 3 7 64615273353968 := fork 3 6 21570770568349233 29907277847880723 c453 c379 (by decide +kernel)
theorem n2175 : No 3 7 64615281742576 := fork 2 3 0 0 n2173 n2174 (by decide +kernel)
theorem n2176 : No 3 7 47023096746736 := fork 3 6 27729729424745298 10767142637098083 n1751 n1402 (by decide +kernel)
theorem n2177 : No 3 7 64615282791152 := fork 2 6 0 0 n2175 n2176 (by decide +kernel)
theorem n2178 : No 3 7 64340470813424 := fork 3 6 20864935845299779 48493000239809569 c352 c49 (by decide +kernel)
theorem n2179 : No 3 7 64340462555888 := fork 3 6 28360840038147378 48422648675500324 c379 c352 (by decide +kernel)
theorem n2180 : No 3 7 64340470944496 := fork 2 3 0 0 n2178 n2179 (by decide +kernel)
theorem n2181 : No 3 7 46748285948656 := fork 3 6 21433924853970498 10876406607205218 n2125 n1448 (by decide +kernel)
theorem n2182 : No 3 7 64340471993072 := fork 2 6 0 0 n2180 n2181 (by decide +kernel)
theorem n2183 : No 3 7 64615349900016 := fork 3 5 0 0 n2177 n2182 (by decide +kernel)
theorem n2184 : No 3 7 205352838255344 := fork 5 6 21434569100113473 0 n2160 n2183 (by decide +kernel)
theorem n2185 : No 3 7 205490277208816 := fork 2 5 0 0 n2172 n2184 (by decide +kernel)
theorem n2186 : No 3 7 205490277209840 := fork 1 3 0 56372649259250689 n2185 n1850 (by decide +kernel)
theorem n2187 : No 3 7 205558996686576 := fork 1 5 0 0 n2154 n2186 (by decide +kernel)
theorem n2188 : No 3 7 205558996719344 := fork 1 2 0 0 n2153 n2187 (by decide +kernel)
theorem n2189 : No 3 7 194563744658672 := fork 2 3 9124349876519013 10775952974107744 n1832 n2049 (by decide +kernel)
theorem n2190 : No 3 7 194563669128944 := fork 1 3 27068379641831493 2430764159664438 n1861 n1711 (by decide +kernel)
theorem n2191 : No 3 7 194288858330864 := fork 1 5 27066446921293893 27066446921293893 n1827 n1806 (by decide +kernel)
theorem n2192 : No 3 7 194563736237808 := fork 3 5 0 0 n2190 n2191 (by decide +kernel)
theorem n2193 : No 3 7 194563744626416 := fork 2 3 1911510698971158 0 n1464 n2192 (by decide +kernel)
theorem n2194 : No 3 7 194563744659184 := fork 1 2 0 0 n2189 n2193 (by decide +kernel)
theorem n2195 : No 3 7 194426239116528 := fork 1 3 39587237641724688 29313807348491073 n2120 n2166 (by decide +kernel)
theorem n2196 : No 3 7 194426230695664 := fork 1 3 57003502111826704 11967910840107873 c453 c387 (by decide +kernel)
theorem n2197 : No 3 7 194426239084272 := fork 2 3 57005434578678048 0 n2120 n2196 (by decide +kernel)
theorem n2198 : No 3 7 194426239117040 := fork 1 2 0 0 n2195 n2197 (by decide +kernel)
theorem n2199 : No 3 7 194151428317424 := fork 2 3 45678164506248274 28161285104493828 c350 c166 (by decide +kernel)
theorem n2200 : No 3 7 194151428318448 := fork 1 3 0 36668767027475538 n2199 n1829 (by decide +kernel)
theorem n2201 : No 3 7 194151428286192 := fork 2 3 12461909971317858 12461909971317858 n2076 n1993 (by decide +kernel)
theorem n2202 : No 3 7 194151428318960 := fork 1 2 0 0 n2200 n2201 (by decide +kernel)
theorem n2203 : No 3 7 194426306225904 := fork 3 5 0 0 n2198 n2202 (by decide +kernel)
theorem n2204 : No 3 7 194357519513328 := fork 1 2 12462554217460833 57005434578678048 n2155 n2127 (by decide +kernel)
theorem n2205 : No 3 7 194357511254768 := fork 1 2 46867835550715954 47406819083371009 c396 c118 (by decide +kernel)
theorem n2206 : No 3 7 194357511255792 := fork 1 3 0 47501402064622128 n2205 n2121 (by decide +kernel)
theorem n2207 : No 3 7 194357519644400 := fork 2 3 0 0 n2204 n2206 (by decide +kernel)
theorem n2208 : No 3 7 194082708845808 := fork 1 3 37933291349103393 39512336092250643 n1459 n1178 (by decide +kernel)
theorem n2209 : No 3 7 194082708813552 := fork 2 3 37790268887815218 37720690434396468 n829 n904 (by decide +kernel)
theorem n2210 : No 3 7 194082708846320 := fork 1 2 0 0 n2208 n2209 (by decide +kernel)
theorem n2211 : No 3 7 194357586753264 := fork 3 5 0 0 n2207 n2210 (by decide +kernel)
theorem n2212 : No 3 7 194426306230000 := fork 1 5 0 0 n2203 n2211 (by decide +kernel)
theorem n2213 : No 3 7 194563745183472 := fork 2 5 0 0 n2194 n2212 (by decide +kernel)
theorem n2214 : No 3 7 159379506787568 := fork 2 3 9124349876519013 10709965935300708 n1811 n2046 (by decide +kernel)
theorem n2215 : No 3 7 159379506755312 := fork 2 3 1911510698971158 27068379641831493 n1458 n1804 (by decide +kernel)
theorem n2216 : No 3 7 159379506788080 := fork 1 2 0 0 n2214 n2215 (by decide +kernel)
theorem n2217 : No 3 7 158967190447344 := fork 1 3 20836306918716948 36668767027475538 n1920 n1678 (by decide +kernel)
theorem n2218 : No 3 7 158967190415088 := fork 2 3 12461909971317858 12461909971317858 n2077 n1994 (by decide +kernel)
theorem n2219 : No 3 7 158967190447856 := fork 1 2 0 0 n2217 n2218 (by decide +kernel)
theorem n2220 : No 3 7 159242068354800 := fork 3 5 39586979943682848 0 n2207 n2219 (by decide +kernel)
theorem n2221 : No 3 7 159173281771760 := fork 2 3 56930549407745074 56893706641477699 c86 c214 (by decide +kernel)
theorem n2222 : No 3 7 159173277578480 := fork 2 3 10705174326891108 48519808888750099 c154 c228 (by decide +kernel)
theorem n2223 : No 3 7 159173281772784 := fork 1 3 0 0 n2221 n2222 (by decide +kernel)
theorem n2224 : No 3 7 159173281740528 := fork 2 3 29276441133015348 54687923910485073 n1671 n2044 (by decide +kernel)
theorem n2225 : No 3 7 159173281773296 := fork 1 2 0 0 n2223 n2224 (by decide +kernel)
theorem n2226 : No 3 7 158898470974704 := fork 1 3 37933291349103393 37933291349103393 n1453 n1476 (by decide +kernel)
theorem n2227 : No 3 7 158898470942448 := fork 2 3 37262503306478898 37196532608808258 n687 n655 (by decide +kernel)
theorem n2228 : No 3 7 158898470975216 := fork 1 2 0 0 n2226 n2227 (by decide +kernel)
theorem n2229 : No 3 7 159173348882160 := fork 3 5 0 0 n2225 n2228 (by decide +kernel)
theorem n2230 : No 3 7 159242068358896 := fork 1 5 0 0 n2220 n2229 (by decide +kernel)
theorem n2231 : No 3 7 159379507312368 := fork 2 5 0 0 n2216 n2230 (by decide +kernel)
theorem n2232 : No 3 7 194563879401200 := fork 3 6 0 0 n2213 n2231 (by decide +kernel)
theorem n2233 : No 3 7 56025279946992 := fork 2 5 9124349876519013 45606403404017748 n1679 n2156 (by decide +kernel)
theorem n2234 : No 3 7 55887832735984 := fork 3 5 46303057803486483 19854992788968978 c226 c94 (by decide +kernel)
theorem n2235 : No 3 7 56025271689456 := fork 2 5 27596145223163988 0 n1994 n2234 (by decide +kernel)
theorem n2236 : No 3 7 56025280078064 := fork 2 3 0 0 n2233 n2235 (by decide +kernel)
theorem n2237 : No 3 7 55956559950064 := fork 3 5 21535063548368434 21395020772869684 c233 c87 (by decide +kernel)
theorem n2238 : No 3 7 55956560081136 := fork 2 3 0 27596145223163988 n2237 n1993 (by decide +kernel)
theorem n2239 : No 3 7 55819054543088 := fork 2 3 55205003343758659 55875026294165554 c217 c116 (by decide +kernel)
theorem n2240 : No 3 7 55544243745008 := fork 2 3 48558970937541409 28150292622239028 c90 c93 (by decide +kernel)
theorem n2241 : No 3 7 55819121651952 := fork 3 5 0 0 n2239 n2240 (by decide +kernel)
theorem n2242 : No 3 7 55956560605424 := fork 2 5 0 0 n2238 n2241 (by decide +kernel)
theorem n2243 : No 3 7 56025280082160 := fork 1 5 0 0 n2236 n2242 (by decide +kernel)
theorem n2244 : No 3 7 56025275753712 := fork 2 5 9124349876519013 45606403404017748 n1678 n2155 (by decide +kernel)
theorem n2245 : No 3 7 56025267496176 := fork 3 5 2432310331114278 2968966529286678 n1808 n2043 (by decide +kernel)
theorem n2246 : No 3 7 56025275884784 := fork 2 3 0 0 n2244 n2245 (by decide +kernel)
theorem n2247 : No 3 7 55956555756784 := fork 3 5 55283488501482754 21403669764380164 c156 c215 (by decide +kernel)
theorem n2248 : No 3 7 55819117327600 := fork 3 5 11340391923389538 10701043089429348 c387 c157 (by decide +kernel)
theorem n2249 : No 3 7 55956556281072 := fork 2 5 0 0 n2247 n2248 (by decide +kernel)
theorem n2250 : No 3 7 55681670116592 := fork 2 5 55803136595547139 10142353743619428 c394 c224 (by decide +kernel)
theorem n2251 : No 3 7 55956548023536 := fork 3 5 2432310331114278 0 n1814 n2250 (by decide +kernel)
theorem n2252 : No 3 7 55956556412144 := fork 2 3 0 0 n2249 n2251 (by decide +kernel)
theorem n2253 : No 3 7 56025275888880 := fork 1 5 0 0 n2246 n2252 (by decide +kernel)
theorem n2254 : No 3 7 56025280083184 := fork 1 3 0 0 n2243 n2253 (by decide +kernel)
theorem n2255 : No 3 7 56025279919856 := fork 2 5 1735631737868358 57005434578678048 n737 n2148 (by decide +kernel)
theorem n2256 : No 3 7 56025271662320 := fork 2 5 27068379641831493 54687923910485073 n1713 n2062 (by decide +kernel)
theorem n2257 : No 3 7 56025280050928 := fork 2 3 0 0 n2255 n2256 (by decide +kernel)
theorem n2258 : No 3 7 56025280083696 := fork 1 2 0 0 n2254 n2257 (by decide +kernel)
theorem n2259 : No 3 7 56025414301424 := fork 3 6 0 20976623500408353 n2258 n938 (by decide +kernel)
theorem n2260 : No 3 7 196762902656752 := fork 5 6 0 0 n2232 n2259 (by decide +kernel)
theorem n2261 : No 3 7 176971551269104 := fork 3 5 20976494651389458 19854992788968978 c156 c160 (by decide +kernel)
theorem n2262 : No 3 7 176971559657712 := fork 2 3 54613465282719828 0 n2240 n2261 (by decide +kernel)
theorem n2263 : No 3 7 176834121228528 := fork 3 5 29313034237600578 29841307150213908 n2076 n1914 (by decide +kernel)
theorem n2264 : No 3 7 176971560182000 := fork 2 5 0 0 n2262 n2263 (by decide +kernel)
theorem n2265 : No 3 7 176971560183024 := fork 1 3 0 55215689491817793 n2264 n2246 (by decide +kernel)
theorem n2266 : No 3 7 176834116871920 := fork 3 5 55912400565654274 48484641159648259 c387 c213 (by decide +kernel)
theorem n2267 : No 3 7 176971555825392 := fork 2 5 57005434578678048 0 n2261 n2266 (by decide +kernel)
theorem n2268 : No 3 7 176971480458992 := fork 2 5 30470227611509779 18586884919985748 c157 c166 (by decide +kernel)
theorem n2269 : No 3 7 176696669660912 := fork 2 5 55908277397049859 18586611113731668 c379 c159 (by decide +kernel)
theorem n2270 : No 3 7 176971547567856 := fork 3 5 0 0 n2268 n2269 (by decide +kernel)
theorem n2271 : No 3 7 176971555956464 := fork 2 3 0 0 n2267 n2270 (by decide +kernel)
theorem n2272 : No 3 7 176971560150768 := fork 1 3 55176414699271428 0 n2242 n2271 (by decide +kernel)
theorem n2273 : No 3 7 176971560183536 := fork 1 2 0 0 n2265 n2272 (by decide +kernel)
theorem n2274 : No 3 7 176627958084848 := fork 2 3 48422793630650884 10142361812411748 c233 c159 (by decide +kernel)
theorem n2275 : No 3 7 176627962279152 := fork 1 3 55210922076026178 0 n2143 n2274 (by decide +kernel)
theorem n2276 : No 3 7 176627962246896 := fork 2 3 29839116716892468 37196532608808258 n1914 n1808 (by decide +kernel)
theorem n2277 : No 3 7 176627962279664 := fork 1 2 0 0 n2275 n2276 (by decide +kernel)
theorem n2278 : No 3 7 176902840186608 := fork 3 5 39584918359380528 0 n2202 n2277 (by decide +kernel)
theorem n2279 : No 3 7 176765334647024 := fork 2 3 56893698588410179 56899762545307714 c93 c353 (by decide +kernel)
theorem n2280 : No 3 7 176765334614768 := fork 2 3 56928874370565139 48420860895310084 c93 c243 (by decide +kernel)
theorem n2281 : No 3 7 176765334647536 := fork 1 2 0 0 n2279 n2280 (by decide +kernel)
theorem n2282 : No 3 7 176765322065648 := fork 1 2 56964058205798419 56964066258862339 c211 c211 (by decide +kernel)
theorem n2283 : No 3 7 176765330454256 := fork 2 3 46764466139910978 0 n1830 n2282 (by decide +kernel)
theorem n2284 : No 3 7 176765334648560 := fork 1 3 0 0 n2281 n2283 (by decide +kernel)
theorem n2285 : No 3 7 176490523849968 := fork 1 3 37722236605846308 37731127221703188 n734 n1129 (by decide +kernel)
theorem n2286 : No 3 7 176490523850480 := fork 1 2 0 57005434578678048 n2285 n2285 (by decide +kernel)
theorem n2287 : No 3 7 176765401757424 := fork 3 5 0 0 n2284 n2286 (by decide +kernel)
theorem n2288 : No 3 7 176902840710896 := fork 2 5 0 0 n2278 n2287 (by decide +kernel)
theorem n2289 : No 3 7 176971560187632 := fork 1 5 0 0 n2273 n2288 (by decide +kernel)
theorem n2290 : No 3 7 141787322311920 := fork 1 3 46203715209737538 46203715209737538 n831 n808 (by decide +kernel)
theorem n2291 : No 3 7 141787322279664 := fork 1 3 46169054823724308 46268010870228243 n907 n1028 (by decide +kernel)
theorem n2292 : No 3 7 141787322312432 := fork 1 2 0 0 n2290 n2291 (by decide +kernel)
theorem n2293 : No 3 7 141443724408048 := fork 1 3 46203715209737538 46203715209737538 n923 n892 (by decide +kernel)
theorem n2294 : No 3 7 141443724375792 := fork 2 3 45078347878904133 45675949628404818 n761 n806 (by decide +kernel)
theorem n2295 : No 3 7 141443724408560 := fork 1 2 0 0 n2293 n2294 (by decide +kernel)
theorem n2296 : No 3 7 141718602315504 := fork 3 5 39584918359380528 0 n2210 n2295 (by decide +kernel)
theorem n2297 : No 3 7 141581096776944 := fork 1 3 46203715209737538 46203715209737538 n930 n886 (by decide +kernel)
theorem n2298 : No 3 7 141581096777456 := fork 1 2 0 57005434578678048 n2297 n2297 (by decide +kernel)
theorem n2299 : No 3 7 141306285978864 := fork 1 3 36138939861844773 37722236605846308 n478 n509 (by decide +kernel)
theorem n2300 : No 3 7 141306285979376 := fork 1 2 0 57005434578678048 n2299 n2299 (by decide +kernel)
theorem n2301 : No 3 7 141581163886320 := fork 3 5 0 0 n2298 n2300 (by decide +kernel)
theorem n2302 : No 3 7 141718602839792 := fork 2 5 0 0 n2296 n2301 (by decide +kernel)
theorem n2303 : No 3 7 141787322316528 := fork 1 5 0 0 n2292 n2302 (by decide +kernel)
theorem n2304 : No 3 7 176971694405360 := fork 3 6 0 0 n2289 n2303 (by decide +kernel)
theorem n2305 : No 3 7 38433229305584 := fork 3 6 29981623731905313 47397887916983073 n824 n242 (by decide +kernel)
theorem n2306 : No 3 7 179170717660912 := fork 5 6 0 0 n2304 n2305 (by decide +kernel)
theorem n2307 : No 3 7 196762903705328 := fork 2 6 0 0 n2260 n2306 (by decide +kernel)
theorem n2308 : No 3 7 205558996727536 := fork 1 6 0 0 n2188 n2307 (by decide +kernel)
theorem n2309 : No 3 7 205561144211184 := fork 3 4 45253985533178389 0 n1902 n2308 (by decide +kernel)
theorem n2310 : No 3 7 205557923235056 := fork 1 3 1911518752035078 27105882791830533 n1501 n1823 (by decide +kernel)
theorem n2311 : No 3 7 205557923202800 := fork 1 3 18133867909170693 54788941542339153 n1823 n1789 (by decide +kernel)
theorem n2312 : No 3 7 205557923235568 := fork 1 2 0 0 n2310 n2311 (by decide +kernel)
theorem n2313 : No 3 7 203290111824112 := fork 2 3 3032762916352518 39585047208403248 n1678 n2268 (by decide +kernel)
theorem n2314 : No 3 7 185697926828272 := fork 3 6 47503721346966288 39585047208403248 n2199 n2282 (by decide +kernel)
theorem n2315 : No 3 7 203290112872688 := fork 2 6 0 0 n2313 n2314 (by decide +kernel)
theorem n2316 : No 3 7 203290179981552 := fork 3 5 0 54683156494693458 n2315 n1923 (by decide +kernel)
theorem n2317 : No 3 7 202877862596848 := fork 3 6 37790268887815218 36106598774879253 n981 n761 (by decide +kernel)
theorem n2318 : No 3 7 185285677601008 := fork 3 6 36139584123716373 36701752376312658 n761 n695 (by decide +kernel)
theorem n2319 : No 3 7 202877863645424 := fork 2 6 0 0 n2317 n2318 (by decide +kernel)
theorem n2320 : No 3 7 203152741552368 := fork 3 5 54716141843530578 0 n1923 n2319 (by decide +kernel)
theorem n2321 : No 3 7 203290180505840 := fork 2 5 0 0 n2316 n2320 (by decide +kernel)
theorem n2322 : No 3 7 64751571226864 := fork 3 5 36710514411585874 19880029798356483 c222 c165 (by decide +kernel)
theorem n2323 : No 3 7 64751579615472 := fork 2 3 47505782931272208 0 n1994 n2322 (by decide +kernel)
theorem n2324 : No 3 7 64614141186288 := fork 3 5 47505782931272208 54716141843530578 n2013 n1966 (by decide +kernel)
theorem n2325 : No 3 7 64751580139760 := fork 2 5 0 0 n2323 n2324 (by decide +kernel)
theorem n2326 : No 3 7 29567341744368 := fork 2 3 47505782931272208 47505782931272208 n2077 n2082 (by decide +kernel)
theorem n2327 : No 3 7 29429903315184 := fork 3 5 47505782931272208 2892317435507718 n2091 n1908 (by decide +kernel)
theorem n2328 : No 3 7 29567342268656 := fork 2 5 0 0 n2326 n2327 (by decide +kernel)
theorem n2329 : No 3 7 64751714357488 := fork 3 6 0 0 n2325 n2328 (by decide +kernel)
theorem n2330 : No 3 7 11975156748528 := fork 3 5 11969561684619873 11969561684619873 n944 n950 (by decide +kernel)
theorem n2331 : No 3 7 11837718319344 := fork 3 5 11967500100313953 11368996403495778 n950 n786 (by decide +kernel)
theorem n2332 : No 3 7 11975157272816 := fork 2 5 0 0 n2330 n2331 (by decide +kernel)
theorem n2333 : No 3 7 47159529361648 := fork 3 6 57003501843391248 0 n2328 n2332 (by decide +kernel)
theorem n2334 : No 3 7 64751715406064 := fork 2 6 0 0 n2329 n2333 (by decide +kernel)
theorem n2335 : No 3 7 205489203761392 := fork 5 6 0 0 n2321 n2334 (by decide +kernel)
theorem n2336 : No 3 7 205489203762416 := fork 1 3 0 54687923910485073 n2335 n1876 (by decide +kernel)
theorem n2337 : No 3 7 205489203730160 := fork 1 3 54722970843628113 54788941542339153 n1876 n1662 (by decide +kernel)
theorem n2338 : No 3 7 205489203762928 := fork 1 2 0 0 n2336 n2337 (by decide +kernel)
theorem n2339 : No 3 7 205557923239664 := fork 1 5 0 0 n2312 n2338 (by decide +kernel)
theorem n2340 : No 3 7 194562671173872 := fork 2 3 3529862446063878 12392202653151588 n1774 n1892 (by decide +kernel)
theorem n2341 : No 3 7 194425232744688 := fork 3 5 39587237641724688 47501530913644848 n2121 n2282 (by decide +kernel)
theorem n2342 : No 3 7 194562671698160 := fork 2 5 0 0 n2340 n2341 (by decide +kernel)
theorem n2343 : No 3 7 194562600396016 := fork 2 3 3494557814702598 55737165629444868 n2120 n2199 (by decide +kernel)
theorem n2344 : No 3 7 194287789597936 := fork 2 5 47501402064622128 36668767027475538 n2205 n1830 (by decide +kernel)
theorem n2345 : No 3 7 194562667504880 := fork 3 5 0 0 n2343 n2344 (by decide +kernel)
theorem n2346 : No 3 7 194562671699184 := fork 1 3 0 0 n2342 n2345 (by decide +kernel)
theorem n2347 : No 3 7 194562666817264 := fork 3 5 45717712866918738 20278044685309444 c157 c156 (by decide +kernel)
theorem n2348 : No 3 7 194425228388080 := fork 3 5 39589291441402369 47359016080577539 c116 c93 (by decide +kernel)
theorem n2349 : No 3 7 194562667341552 := fork 2 5 0 0 n2347 n2348 (by decide +kernel)
theorem n2350 : No 3 7 194562667472624 := fork 2 3 0 57003501843391248 n2349 n2349 (by decide +kernel)
theorem n2351 : No 3 7 194562671666928 := fork 1 3 57003501843391248 0 n2345 n2350 (by decide +kernel)
theorem n2352 : No 3 7 194562671699696 := fork 1 2 0 0 n2346 n2351 (by decide +kernel)
theorem n2353 : No 3 7 194493884430064 := fork 1 3 27773683099525458 20280106285340164 c160 c90 (by decide +kernel)
theorem n2354 : No 3 7 194493884462832 := fork 1 2 46804151637857313 0 n2043 n2353 (by decide +kernel)
theorem n2355 : No 3 7 194493884593904 := fork 2 3 0 57003501843391248 n2354 n2354 (by decide +kernel)
theorem n2356 : No 3 7 194493951702768 := fork 3 5 0 47501402064622128 n2355 n2225 (by decide +kernel)
theorem n2357 : No 3 7 194356513273584 := fork 3 5 47501530913644848 47501530913644848 n2225 n2298 (by decide +kernel)
theorem n2358 : No 3 7 194493952227056 := fork 2 5 0 0 n2356 n2357 (by decide +kernel)
theorem n2359 : No 3 7 194562671703792 := fork 1 5 0 0 n2352 n2358 (by decide +kernel)
theorem n2360 : No 3 7 159378433302768 := fork 2 3 46268010870228243 46169054823724308 n1795 n1611 (by decide +kernel)
theorem n2361 : No 3 7 159240994873584 := fork 3 5 20836306918716948 20836306918716948 n1671 n1905 (by decide +kernel)
theorem n2362 : No 3 7 159378433827056 := fork 2 5 0 0 n2360 n2361 (by decide +kernel)
theorem n2363 : No 3 7 159378433828080 := fork 1 3 0 55737165629444868 n2362 n2236 (by decide +kernel)
theorem n2364 : No 3 7 159378433270512 := fork 2 3 46203715209737538 3459510881559558 n1920 n2127 (by decide +kernel)
theorem n2365 : No 3 7 159240994841328 := fork 3 5 37766303003857473 36701752376312658 n2044 n1809 (by decide +kernel)
theorem n2366 : No 3 7 159378433794800 := fork 2 5 0 0 n2364 n2365 (by decide +kernel)
theorem n2367 : No 3 7 159378420688624 := fork 3 5 56371972799804434 56306292015567364 c215 c157 (by decide +kernel)
theorem n2368 : No 3 7 159378429077232 := fork 2 3 46203715209737538 0 n1919 n2367 (by decide +kernel)
theorem n2369 : No 3 7 159240923539184 := fork 2 3 56366077959279619 39512755122094339 c228 c214 (by decide +kernel)
theorem n2370 : No 3 7 159240990648048 := fork 3 5 0 36668767027475538 n2369 n1617 (by decide +kernel)
theorem n2371 : No 3 7 159378429601520 := fork 2 5 0 0 n2368 n2370 (by decide +kernel)
theorem n2372 : No 3 7 159378433795824 := fork 1 3 0 0 n2366 n2371 (by decide +kernel)
theorem n2373 : No 3 7 159378433828592 := fork 1 2 0 0 n2363 n2372 (by decide +kernel)
theorem n2374 : No 3 7 159034835924208 := fork 1 3 20272987072968228 20371943119472163 n1954 n1959 (by decide +kernel)
theorem n2375 : No 3 7 159034835891952 := fork 2 3 12392202653151588 46203715209737538 n1905 n1679 (by decide +kernel)
theorem n2376 : No 3 7 159034835924720 := fork 1 2 0 0 n2374 n2375 (by decide +kernel)
theorem n2377 : No 3 7 159309713831664 := fork 3 5 39584918359380528 0 n2277 n2376 (by decide +kernel)
theorem n2378 : No 3 7 159172208293104 := fork 1 3 29343958002132003 29343958002132003 n1911 n1924 (by decide +kernel)
theorem n2379 : No 3 7 159172199872240 := fork 1 3 56998984343097859 47505517448605954 c383 c71 (by decide +kernel)
theorem n2380 : No 3 7 159172208260848 := fork 2 3 12490772151550563 0 n1911 n2379 (by decide +kernel)
theorem n2381 : No 3 7 159172208293616 := fork 1 2 0 0 n2378 n2380 (by decide +kernel)
theorem n2382 : No 3 7 158897397495024 := fork 1 3 37161485675672868 37260441722176803 n758 n765 (by decide +kernel)
theorem n2383 : No 3 7 158897397462768 := fork 2 3 37260441722176803 37260441722176803 n781 n774 (by decide +kernel)
theorem n2384 : No 3 7 158897397495536 := fork 1 2 0 0 n2382 n2383 (by decide +kernel)
theorem n2385 : No 3 7 159172275402480 := fork 3 5 0 0 n2381 n2384 (by decide +kernel)
theorem n2386 : No 3 7 159309714355952 := fork 2 5 0 0 n2377 n2385 (by decide +kernel)
theorem n2387 : No 3 7 159378433832688 := fork 1 5 0 0 n2373 n2386 (by decide +kernel)
theorem n2388 : No 3 7 194562805921520 := fork 3 6 0 0 n2359 n2387 (by decide +kernel)
theorem n2389 : No 3 7 141786248306928 := fork 3 5 45708934977241938 45708934977241938 n680 n687 (by decide +kernel)
theorem n2390 : No 3 7 141648809877744 := fork 3 5 45675949628404818 45708934977241938 n687 n695 (by decide +kernel)
theorem n2391 : No 3 7 141786248831216 := fork 2 5 0 0 n2389 n2390 (by decide +kernel)
theorem n2392 : No 3 7 141786248832240 := fork 1 3 0 45675949628404818 n2391 n658 (by decide +kernel)
theorem n2393 : No 3 7 141786248799984 := fork 1 3 45708934977241938 45708934977241938 n658 n622 (by decide +kernel)
theorem n2394 : No 3 7 141786248832752 := fork 1 2 0 0 n2392 n2393 (by decide +kernel)
theorem n2395 : No 3 7 141717528835824 := fork 3 5 39585047208403248 39589170377011488 n2286 n2384 (by decide +kernel)
theorem n2396 : No 3 7 141580090406640 := fork 3 5 39586979943682848 37790268887815218 n2384 n569 (by decide +kernel)
theorem n2397 : No 3 7 141717529360112 := fork 2 5 0 0 n2395 n2396 (by decide +kernel)
theorem n2398 : No 3 7 141786248836848 := fork 1 5 0 0 n2394 n2397 (by decide +kernel)
theorem n2399 : No 3 7 176970620925680 := fork 3 6 57003501843391248 0 n2387 n2398 (by decide +kernel)
theorem n2400 : No 3 7 194562806970096 := fork 2 6 0 0 n2388 n2399 (by decide +kernel)
theorem n2401 : No 3 7 56024206467312 := fork 2 5 28323981102834963 28193714743633218 n1793 n1623 (by decide +kernel)
theorem n2402 : No 3 7 56024206598384 := fork 2 3 0 57003501843391248 n2401 n2401 (by decide +kernel)
theorem n2403 : No 3 7 55955478212848 := fork 3 5 46164545107993908 19879345254389283 c225 c94 (by decide +kernel)
theorem n2404 : No 3 7 55955486601456 := fork 2 3 28325656140014898 0 n1801 n2403 (by decide +kernel)
theorem n2405 : No 3 7 55817981063408 := fork 2 3 28323594555712803 39442395504709699 c94 c86 (by decide +kernel)
theorem n2406 : No 3 7 55543170265328 := fork 2 3 47499058891522339 47499066944589859 c98 c98 (by decide +kernel)
theorem n2407 : No 3 7 55818048172272 := fork 3 5 0 0 n2405 n2406 (by decide +kernel)
theorem n2408 : No 3 7 55955487125744 := fork 2 5 0 0 n2404 n2407 (by decide +kernel)
theorem n2409 : No 3 7 56024206602480 := fork 1 5 0 0 n2402 n2408 (by decide +kernel)
theorem n2410 : No 3 7 55955407434992 := fork 2 5 10309487046960483 55883788029546514 c361 c57 (by decide +kernel)
theorem n2411 : No 3 7 55955415823600 := fork 2 3 18166321723475493 0 n2081 n2410 (by decide +kernel)
theorem n2412 : No 3 7 55680604501232 := fork 2 3 39417793396216324 56401245688381459 c214 c215 (by decide +kernel)
theorem n2413 : No 3 7 55543166072048 := fork 2 3 56471347609805059 57005289891966994 c366 c58 (by decide +kernel)
theorem n2414 : No 3 7 55680605025520 := fork 2 5 0 0 n2412 n2413 (by decide +kernel)
theorem n2415 : No 3 7 55955482932464 := fork 3 5 0 0 n2411 n2414 (by decide +kernel)
theorem n2416 : No 3 7 56024202409200 := fork 1 5 55737165629444868 0 n2264 n2415 (by decide +kernel)
theorem n2417 : No 3 7 56024206603504 := fork 1 3 0 0 n2409 n2416 (by decide +kernel)
theorem n2418 : No 3 7 56024206440176 := fork 2 5 28193714743633218 47501530913644848 n1917 n2104 (by decide +kernel)
theorem n2419 : No 3 7 55886692119280 := fork 1 5 46168668276602148 39417922245239044 c156 c214 (by decide +kernel)
theorem n2420 : No 3 7 55886692120304 := fork 1 3 0 2333354283566118 n2419 n1934 (by decide +kernel)
theorem n2421 : No 3 7 55611881318128 := fork 1 3 28323594555712803 39512755122094339 c93 c216 (by decide +kernel)
theorem n2422 : No 3 7 55543161845488 := fork 1 3 56471218760782339 47505517448605954 c366 c73 (by decide +kernel)
theorem n2423 : No 3 7 55611881322224 := fork 1 5 0 0 n2421 n2422 (by decide +kernel)
theorem n2424 : No 3 7 55886759229168 := fork 3 5 0 0 n2420 n2423 (by decide +kernel)
theorem n2425 : No 3 7 56024198182640 := fork 2 5 37720585729888308 0 n2148 n2424 (by decide +kernel)
theorem n2426 : No 3 7 56024206571248 := fork 2 3 0 0 n2418 n2425 (by decide +kernel)
theorem n2427 : No 3 7 56024206604016 := fork 1 2 0 0 n2417 n2426 (by decide +kernel)
theorem n2428 : No 3 7 56024340821744 := fork 3 6 0 20976623500408353 n2427 n859 (by decide +kernel)
theorem n2429 : No 3 7 38432155825904 := fork 3 6 29981623731905313 11931937770914658 n859 n126 (by decide +kernel)
theorem n2430 : No 3 7 56024341870320 := fork 2 6 0 0 n2428 n2429 (by decide +kernel)
theorem n2431 : No 3 7 196761830225648 := fork 5 6 0 0 n2400 n2430 (by decide +kernel)
theorem n2432 : No 3 7 205557923247856 := fork 1 6 0 0 n2339 n2431 (by decide +kernel)
theorem n2433 : No 3 7 205560070731504 := fork 3 4 57003501843391248 0 n2308 n2432 (by decide +kernel)
theorem n2434 : No 3 7 205561144473328 := fork 2 4 0 0 n2309 n2433 (by decide +kernel)
theorem n2435 : No 3 7 203358295477488 := fork 1 3 55804658355033138 55737141470188308 n983 n914 (by decide +kernel)
theorem n2436 : No 3 7 203358295445232 := fork 1 3 55176390540014868 55803112167855123 n914 n1032 (by decide +kernel)
theorem n2437 : No 3 7 203358295478000 := fork 1 2 0 0 n2435 n2436 (by decide +kernel)
theorem n2438 : No 3 7 194562067066608 := fork 1 2 54613449176527188 55771673006199618 n911 n980 (by decide +kernel)
theorem n2439 : No 3 7 194562067197680 := fork 2 3 0 57003501843391248 n2438 n2438 (by decide +kernel)
theorem n2440 : No 3 7 159377825131760 := fork 2 3 27760798164083283 10315671799870818 c327 c263 (by decide +kernel)
theorem n2441 : No 3 7 159377829326064 := fork 1 3 55804658355033138 0 n1039 n2440 (by decide +kernel)
theorem n2442 : No 3 7 159377829293808 := fork 2 3 55771673006199618 55734951036866868 n981 n912 (by decide +kernel)
theorem n2443 : No 3 7 159377829326576 := fork 1 2 0 0 n2441 n2442 (by decide +kernel)
theorem n2444 : No 3 7 194562201415408 := fork 3 6 0 0 n2439 n2443 (by decide +kernel)
theorem n2445 : No 3 7 141785644329200 := fork 2 3 29906907423597603 20934892540937763 c256 c256 (by decide +kernel)
theorem n2446 : No 3 7 141785644330224 := fork 1 3 0 46797451488744498 n2445 n543 (by decide +kernel)
theorem n2447 : No 3 7 141785644330736 := fork 1 2 0 57005434578678048 n2446 n2446 (by decide +kernel)
theorem n2448 : No 3 7 176970016419568 := fork 3 6 57003501843391248 0 n2443 n2447 (by decide +kernel)
theorem n2449 : No 3 7 194562202463984 := fork 2 6 0 0 n2444 n2448 (by decide +kernel)
theorem n2450 : No 3 7 203358295486192 := fork 1 6 0 0 n2437 n2449 (by decide +kernel)
theorem n2451 : No 3 7 203358362595056 := fork 3 5 0 39589299226030608 n2450 n2303 (by decide +kernel)
theorem n2452 : No 3 7 203220924165872 := fork 3 5 39587237641724688 39589299226030608 n2303 n2398 (by decide +kernel)
theorem n2453 : No 3 7 203358363119344 := fork 2 5 0 0 n2451 n2452 (by decide +kernel)
theorem n2454 : No 3 7 202877325729520 := fork 3 6 39589299226030608 47505782931272208 n2447 n2300 (by decide +kernel)
theorem n2455 : No 3 7 185285140733680 := fork 3 6 47503721346966288 55804658355033138 n2300 n569 (by decide +kernel)
theorem n2456 : No 3 7 202877326778096 := fork 2 6 0 0 n2454 n2455 (by decide +kernel)
theorem n2457 : No 3 7 176489047719664 := fork 3 6 55210922076026178 55804658355033138 n569 n596 (by decide +kernel)
theorem n2458 : No 3 7 194081233764080 := fork 2 6 57005434578678048 0 n2455 n2457 (by decide +kernel)
theorem n2459 : No 3 7 202877326786288 := fork 1 6 0 0 n2456 n2458 (by decide +kernel)
theorem n2460 : No 3 7 203152204693232 := fork 3 5 39586979943682848 0 n2398 n2459 (by decide +kernel)
theorem n2461 : No 3 7 203289643646704 := fork 2 5 57005434578678048 0 n2452 n2460 (by decide +kernel)
theorem n2462 : No 3 7 203358363123440 := fork 1 5 0 0 n2453 n2461 (by decide +kernel)
theorem n2463 : No 3 7 64819762747632 := fork 1 5 39061533628969488 56968036150690593 n2028 n1400 (by decide +kernel)
theorem n2464 : No 3 7 64819758554352 := fork 1 5 55737141470188308 56963784133067283 n922 n1189 (by decide +kernel)
theorem n2465 : No 3 7 64819762748656 := fork 1 3 0 0 n2463 n2464 (by decide +kernel)
theorem n2466 : No 3 7 64819762749168 := fork 1 2 0 57005434578678048 n2465 n2465 (by decide +kernel)
theorem n2467 : No 3 7 29635524873456 := fork 1 3 54160029480141333 55737141470188308 n784 n935 (by decide +kernel)
theorem n2468 : No 3 7 29566805400816 := fork 1 3 56968036150690593 56963784133067283 n1513 n1201 (by decide +kernel)
theorem n2469 : No 3 7 29635524877552 := fork 1 5 0 0 n2467 n2468 (by decide +kernel)
theorem n2470 : No 3 7 29635524878064 := fork 1 2 0 57005434578678048 n2469 n2469 (by decide +kernel)
theorem n2471 : No 3 7 64819896966896 := fork 3 6 0 0 n2466 n2470 (by decide +kernel)
theorem n2472 : No 3 7 47227711971056 := fork 3 6 57003501843391248 11931937770914658 n2470 n491 (by decide +kernel)
theorem n2473 : No 3 7 64819898015472 := fork 2 6 0 0 n2471 n2472 (by decide +kernel)
theorem n2474 : No 3 7 38431618957040 := fork 3 6 29908952885060658 46797451488744498 n491 n38 (by decide +kernel)
theorem n2475 : No 3 7 56023805001456 := fork 2 6 57005434578678048 0 n2472 n2474 (by decide +kernel)
theorem n2476 : No 3 7 64819898023664 := fork 1 6 0 0 n2473 n2475 (by decide +kernel)
theorem n2477 : No 3 7 205557386378992 := fork 5 6 0 0 n2462 n2476 (by decide +kernel)
theorem n2478 : No 3 7 205559533862640 := fork 3 4 57003244145349408 0 n2432 n2477 (by decide +kernel)
theorem n2479 : No 3 7 205560607604464 := fork 2 4 57005434578678048 0 n2433 n2478 (by decide +kernel)
theorem n2480 : No 3 7 205561144475376 := fork 1 4 0 0 n2434 n2479 (by decide +kernel)
theorem n2481 : No 3 7 275929888653040 := fork 4 6 0 0 n2117 n2480 (by decide +kernel)
theorem n2482 : No 3 7 275938478587632 := fork 4 5 0 56477797845381648 n2481 n2481 (by decide +kernel)
theorem n2483 : No 3 7 280336525098736 := fork 0 6 47505782931272208 0 n1990 n2482 (by decide +kernel)
theorem n2484 : No 3 7 280370884837104 := fork 0 5 56477797845381648 0 n1991 n2483 (by decide +kernel)
theorem n2485 : No 3 7 280371153272560 := fork 0 4 0 0 n1992 n2484 (by decide +kernel)
theorem n2486 : No 3 7 280370882739960 := fork 0 5 56411827146670608 55215850821653824 n2483 n2483 (by decide +kernel)
theorem n2487 : No 3 7 280371151175416 := fork 0 4 56972578078802448 0 n2484 n2486 (by decide +kernel)
theorem n2488 : No 3 7 280371153272568 := fork 0 3 0 0 n2485 n2487 (by decide +kernel)
theorem n2489 : No 3 7 280371153256188 := fork 0 3 57003501843391248 57001311678505264 n2487 n2487 (by decide +kernel)
theorem n2490 : No 3 7 280371153272572 := fork 0 2 0 0 n2488 n2489 (by decide +kernel)
theorem n2491 : No 3 7 280371153272574 := fork 0 1 0 57005563696132624 n2490 n2490 (by decide +kernel)

end OrientedLatticeShift.Seven

namespace OrientedLatticeShift

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution (k : ℕ) (hc : HasContinuous 3 k) : 8 ≤ k :=
  Check.exclude Seven.n2491 (by decide +kernel) hc
