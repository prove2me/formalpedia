-- Prove2me | solution 1 for OrientedLatticeShift.plane_upper
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T05:25:32.820563+00:00
-- url     : https://prove2.me/submissions/93995e3a-e29a-410b-8eaf-750176bf8526

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Card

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

open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

@[simp] theorem tr_zero (x : FreePart d) : translate 0 x = x := by
  apply Subtype.ext
  funext t
  simp [translate, shift]

theorem tr_add (g h : Lattice d) (x : FreePart d) :
    translate g (translate h x) = translate (g + h) x := by
  apply Subtype.ext
  funext t
  simp [translate, shift, add_assoc]

theorem tr_inj (x : FreePart d) : Function.Injective (fun g => translate g x) := by
  intro g h e
  have he : translate (g - h) x = x := by
    rw [show g - h = -h + g by abel, ← tr_add,show translate g x = translate h x from e,
      tr_add, neg_add_cancel,tr_zero]
  exact sub_eq_zero.mp (x.property _ (congrArg Subtype.val he))

theorem tr_cont (g : Lattice d) : Continuous (@translate d g) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun h => (continuous_apply (h + g)).comp continuous_subtype_val

/-- Separation is measured along each orbit. -/
def Apart (r : ℕ) (A : Set (FreePart d)) : Prop :=
  ∀ x ∈ A, ∀ g : Lattice d, δ g 0 ≤ r → translate g x ∈ A → g = 0

theorem apart_pair {A : Set (FreePart d)} {r : ℕ} (ha : Apart r A) {x : FreePart d}
    {g h : Lattice d} (hg : translate g x ∈ A) (hh : translate h x ∈ A)
    (hne : δ g h ≤ r) : g = h := by
  apply sub_eq_zero.mp
  exact ha _ hh (g - h) (by rw [δ_sub]; exact hne)
    (by rw [tr_add,sub_add_cancel]; exact hg)

theorem apart_neighborhood (x : FreePart d) (r : ℕ) :
    ∃ A : Set (FreePart d), IsClopen A ∧ x ∈ A ∧ Apart r A := by
  have spot (g : Ball d r) : ∃ j, g.val ≠ 0 → x.val j ≠ x.val (j + g.val) := by
    by_cases he : g.val = 0
    · exact ⟨0,fun h => (h he).elim⟩
    by_contra! h
    exact he (x.property g.val (funext fun j => (h j).2.symm))
  choose j hj using spot
  let A (g : Lattice d) : Set (FreePart d) := {y | y.val g = x.val g}
  have ha (g : Lattice d) : IsClopen (A g) :=
    (isClopen_discrete {x.val g}).preimage
       (show Continuous (fun y : FreePart d => y.val g) from
         (continuous_apply g).comp continuous_subtype_val)
  refine ⟨⋂ g : Ball d r, A (j g) ∩ A (j g + g.val),
    isClopen_iInter_of_finite fun g => (ha _).inter (ha _),
    mem_iInter.mpr (fun _ => ⟨rfl,rfl⟩),?_⟩
  intro y hy g hg hit
  by_contra ne
  let v : Ball d r := ⟨g,hg⟩
  have hy₁ : y.val (j v + g) = x.val (j v + g) := (mem_iInter.mp hy v).2
  have hy₂ : y.val (j v + g) = x.val (j v) := (mem_iInter.mp hit v).1
  exact hj v ne (hy₂.symm.trans hy₁)

theorem apart_cover (d r : ℕ) :
    ∃ U : ℕ → Set (FreePart d), (∀ n, IsClopen (U n) ∧ Apart r (U n)) ∧
      ∀ x, ∃ n, x ∈ U n := by
  classical
  choose A ho hi ha using fun x : FreePart d => apart_neighborhood x r
  have cover : (univ : Set (FreePart d)) ⊆ ⋃ x, A x :=
    fun x _ => mem_iUnion.mpr ⟨x,hi x⟩
  obtain ⟨s,hs,hc⟩ := isLindelof_univ.elim_countable_subcover A (fun x => (ho x).2) cover
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    refine ⟨fun _ => ∅, fun _ => ⟨isClopen_empty,fun _ h => h.elim⟩,?_⟩
    intro x
    simpa using hc (mem_univ x)
  obtain ⟨e,he⟩ := Set.Countable.exists_surjective h hs
  refine ⟨fun n => A (e n),fun n => ⟨ho _, ha _⟩,?_⟩
  intro x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hc (mem_univ x))
  obtain ⟨hy,hxy⟩ := mem_iUnion.mp hy
  obtain ⟨n,hn⟩ := he ⟨y,hy⟩
  exact ⟨n, by change x ∈ A (e n); rw [hn]; exact hxy⟩

def near (r : ℕ) (A : Set (FreePart d)) : Set (FreePart d) :=
  ⋃ g : Ball d r, translate g.val ⁻¹' A

theorem near_iff {r : ℕ} {A : Set (FreePart d)} {x : FreePart d} :
    x ∈ near r A ↔ ∃ g : Lattice d, δ g 0 ≤ r ∧ translate g x ∈ A := by
  simp [near, Ball]

theorem clopen_near {A : Set (FreePart d)} (ha : IsClopen A) (r : ℕ) :
    IsClopen (near r A) :=
  isClopen_iUnion_of_finite fun _ => ha.preimage (tr_cont _)

def greedy (r : ℕ) (U : ℕ → Set (FreePart d)) : ℕ → Set (FreePart d)
  | 0 => ∅
  | n + 1 => greedy r U n ∪ (U n \ near r (greedy r U n))

theorem greedy_mono (r : ℕ) (U : ℕ → Set (FreePart d)) : Monotone (greedy r U) :=
  monotone_nat_of_le_succ fun n => by rw [greedy]; exact subset_union_left

theorem greedy_ok (r : ℕ) {U : ℕ → Set (FreePart d)}
    (hs : ∀ n, IsClopen (U n) ∧ Apart r (U n)) (n : ℕ) :
    IsClopen (greedy r U n) ∧ Apart r (greedy r U n) := by
  induction n with
  | zero => exact ⟨isClopen_empty,fun _ h => h.elim⟩
  | succ n ih =>
    rw [greedy]
    refine ⟨ih.1.union ((hs n).1.diff (clopen_near ih.1 _)),?_⟩
    intro x hx g hg hy
    rcases hx with hx|⟨hx,ex⟩ <;> rcases hy with hy|⟨hy,ey⟩
    · exact ih.2 x hx g hg hy
    · exfalso
      apply ey
      apply near_iff.mpr
      have hneg : δ (-g) 0 = δ g 0 := by simp [δ]
      exact ⟨-g,hneg ▸ hg,by rw [tr_add,neg_add_cancel,tr_zero]; exact hx⟩
    · exact (ex (near_iff.mpr ⟨g,hg,hy⟩)).elim
    · exact (hs n).2 _ hx _ hg hy

/-- A clopen maximal separated set, constructed by countably many greedy rounds.
Its complement is open because every omitted point has a nonzero witness. -/
theorem net (d r : ℕ) : ∃ A : Set (FreePart d), IsClopen A ∧ Apart r A ∧
    ∀ x, x ∈ near r A := by
  obtain ⟨U,hs,hc⟩ := apart_cover d r
  let A := ⋃ n, greedy r U n
  have ho : IsOpen A := isOpen_iUnion fun n => (greedy_ok r hs n).1.2
  have ha : Apart r A := by
    intro x hx g hg hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    exact (greedy_ok r hs (max n m)).2 _ (greedy_mono r U (le_max_left _ _) hn)
      _ hg (greedy_mono r U (le_max_right _ _) hm)
  have cover (x) : x ∈ near r A := by
    obtain ⟨n,hn⟩ := hc x
    by_cases he : x ∈ near r (greedy r U n)
    · obtain ⟨g,hg,hx⟩ := near_iff.mp he
      exact near_iff.mpr ⟨g,hg,mem_iUnion.mpr ⟨n,hx⟩⟩
    · have hx : x ∈ greedy r U (n+1) := by rw [greedy]; exact Or.inr ⟨hn,he⟩
      exact near_iff.mpr ⟨0,by simp,by rw [tr_zero]; exact mem_iUnion.mpr ⟨n+1,hx⟩⟩
  refine ⟨A,⟨isOpen_compl_iff.mp ?_,ho⟩,ha,cover⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨g,hg,hx'⟩ := near_iff.mp (cover x)
  refine ⟨translate g ⁻¹' A,?_,ho.preimage (tr_cont _),hx'⟩
  intro y hy hy'
  have he := ha _ hy' g hg hy
  rw [he,tr_zero] at hx'
  exact hx hx'

/-- A bounded palette of translates of a separated set covers at a smaller
radius. Its size is independent of the scale. -/
theorem palette (d r : ℕ) (hr : 0 < r) :
    ∃ M : Ball d 10 → Set (FreePart d),
      (∀ i, IsClopen (M i) ∧ Apart (10*r) (M i)) ∧ ∀ x, ∃ i, x ∈ near r (M i) := by
  obtain ⟨A,ho,ha,hc⟩ := net d (10*r)
  let v (i : Ball d 10) : Lattice d := fun j => r * i.val j
  refine ⟨fun i => translate (v i) ⁻¹' A,fun i => ⟨ho.preimage (tr_cont _),?_⟩,?_⟩
  · intro x hx g hg hy
    apply ha _ hx _ hg
    rw [tr_add,add_comm,← tr_add]
    exact hy
  intro x
  obtain ⟨g,hg,hx⟩ := near_iff.mp (hc x)
  have hr' : (0 : ℤ) < r := by omega
  let a : Lattice d := fun j => g j / (r : ℤ)
  have small : δ a 0 ≤ 10 := by
    apply δ_le.mpr
    intro j
    have hh := δ_le.mp hg j
    rw [Pi.zero_apply] at hh ⊢
    have hlo : (-10 : ℤ) ≤ g j / r := (Int.le_ediv_iff_mul_le hr').mpr (by omega)
    have hhi : g j / (r : ℤ) < 11 := (Int.ediv_lt_iff_lt_mul hr').mpr (by omega)
    unfold a
    omega
  let i : Ball d 10 := ⟨a,small⟩
  refine ⟨i,near_iff.mpr ⟨g - v i,?_,?_⟩⟩
  · rw [δ_sub]
    apply δ_le.mpr
    intro j
    change (g j - r * (g j / (r : ℤ))).natAbs ≤ r
    rw [← Int.emod_def]
    have h1 := Int.emod_nonneg (g j) (ne_of_gt hr')
    have h2 := Int.emod_lt_of_pos (g j) hr'
    omega
  · change translate (v i) (translate (g - v i) x) ∈ A
    rw [tr_add,add_sub_cancel]
    exact hx

end Grid
end OrientedLatticeShift

open OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Plane

/-- The two blocks 012 and 0345, with the same initial vertex. -/
def W (a b : Fin 6) : Prop :=
  (a,b) ∈ ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6))

instance : DecidableRel W := by unfold W; infer_instance
local instance : DecidableRel R7 := by unfold R7; infer_instance

def embed (a : Fin 6) : Fin 7 := a.castSucc
def third (n : ℕ) : Fin 6 := ⟨n%3,by omega⟩

/-- The product table agrees with the four rectangular blocks in Wang's
certificate. -/
def tile (a b : Fin 6) : Fin 7 :=
  let rows : List (List (Fin 7)) :=
    [[0,1,2,3,4,5], [1,2,0,2,0,3], [2,0,1,0,3,1], [3,2,0,1,5,0], [4,0,3,5,0,3], [5,3,1,0,3,1]]
  (rows[a.val]?.getD [])[b.val]?.getD 0

/-- A six-step interpolation from the first word to the second. At a
fixed step the table is a homomorphism on the direct product of W with W. -/
def bridge (a b : Fin 6) (i : ℕ) : Fin 7 :=
  let rows : List (List (List (Fin 7))) :=
   [[[0,1,2,0,1,2,0], [0,1,2,4,5,0,1], [0,6,4,0,3,1,2], [0,1,2,4,5,0,3], [0,6,4,0,3,6,4], [0,6,4,0,3,1,5]],
   [[1,5,0,3,1,2,0], [1,2,0,1,2,0,1], [1,2,4,5,3,1,2], [1,2,0,1,2,0,3], [1,2,0,1,2,6,4], [1,5,0,1,2,4,5]],
   [[2,0,1,2,4,5,0], [2,0,3,4,5,0,1], [2,0,1,2,0,1,2], [2,0,3,4,5,0,3], [2,0,3,2,0,3,4], [2,0,1,2,0,1,5]],
   [[3,1,5,3,1,2,0], [3,2,0,1,2,0,1], [3,2,4,5,3,1,2], [3,2,0,1,2,0,3], [3,2,0,1,2,6,4], [3,4,0,1,2,4,5]],
   [[4,0,1,2,4,5,0], [4,5,0,1,2,0,1], [4,0,6,5,0,1,2], [4,5,0,1,2,0,3], [4,0,6,5,0,3,4], [4,0,6,5,0,1,5]],
   [[5,3,1,2,6,5,0], [5,3,2,4,0,3,1], [5,0,1,2,0,1,2], [5,3,2,4,5,0,3], [5,0,3,2,0,3,4], [5,3,1,2,6,1,5]]]
  ((rows[a.val]?.getD [])[b.val]?.getD [])[i]?.getD 0

theorem tile_comm : ∀ a b, tile a b = tile b a := by decide +kernel
theorem tile_zero : ∀ b, tile 0 b = embed b := by decide +kernel
theorem tile_step : ∀ a a' b, W a a' → R7 (tile a b) (tile a' b) := by decide +kernel

theorem bridge_left : ∀ a b, bridge a b 0 = embed a := by decide +kernel
theorem bridge_right : ∀ a b, bridge a b 6 = embed b := by decide +kernel
theorem bridge_step : ∀ a b, ∀ i : Fin 6, R7 (bridge a b i.val) (bridge a b (i.val+1)) :=
  by decide +kernel

theorem bridge_along : ∀ a a' b b', W a a' → W b b' → ∀ i : Fin 6,
    R7 (bridge a b i.val) (bridge a' b' i.val) := by decide +kernel

theorem bridge_zero : ∀ i : Fin 6, bridge 0 0 i.val = embed (third i.val) := by decide +kernel

theorem bridge_cross : ∀ i j : Fin 6,
    bridge (third i.val) (third i.val) j.val =
      bridge (third j.val) (third j.val) i.val := by decide +kernel

structure Band where
  now : Fin 6
  back : Fin 6
  slot : Option (Fin 6)

def Pinned (x : Band) : Prop :=
  ∀ i, x.slot = some i → x.now = third i.val ∧ x.back = third i.val

def side (x y : Band) : Fin 7 :=
  match y.slot with
  | none => tile x.now y.now
  | some i => bridge x.back x.now i.val

def join (x y : Band) : Fin 7 :=
  match x.slot with
  | none => side x y
  | some i => bridge y.back y.now i.val

theorem join_comm {x y : Band} (hx : Pinned x) (hy : Pinned y) :
    join x y = join y x := by
  cases a : x.slot <;> cases b : y.slot <;> simp only [join,side,a,b]
  · exact tile_comm _ _
  · obtain ⟨e,f⟩ := hx _ a
    obtain ⟨u,v⟩ := hy _ b
    rw [e,f,u,v]
    exact bridge_cross _ _

theorem side_pin {x y : Band} (hx : x.now = 0 ∧ x.back = 0) (hy : Pinned y) :
    side x y = embed y.now := by
  cases h : y.slot with
  | none => simp [side,h,hx.1,tile_zero]
  | some i => simp [side,h,hx.1,hx.2,(hy i h).1,bridge_zero]

theorem side_step {x u y : Band} (e : W x.now u.now) (f : W x.back u.back) :
    R7 (side x y) (side u y) := by
  cases h : y.slot with
  | none => simp only [side,h]; exact tile_step _ _ _ e
  | some i => simp only [side,h]; exact bridge_along _ _ _ _ f e i

/-- The three ways a unit step can meet a transition interval. -/
def RegularStep (x y u v : Band) : Prop :=
  (x.slot = none ∧ u.slot = none ∧ y.now = v.now ∧
    (y.slot = v.slot ∨ (u.now = 0 ∧ u.back = 0))) ∨
  (x.slot = none ∧ u.slot = some 0 ∧ y.now = v.back) ∨
  (∃ i, x.slot = some i ∧ y.now = v.now ∧
    ((∃ j, u.slot = some j ∧ j.val = i.val + 1 ∧ y.back = v.back) ∨
      (i.val + 1 = 6 ∧ u.slot = none ∧ u.now = 0 ∧ u.back = 0)))

theorem join_step {x y u v : Band} (e : W x.now u.now) (f : W x.back u.back)
    (hy : Pinned y) (hu : Pinned u) (hv : Pinned v) (h : RegularStep x y u v) :
    R7 (join x y) (join u v) := by
  rcases h with ⟨a,b,c,l⟩ | ⟨a,b,c⟩ | ⟨i,a,c,l⟩
  · have same : side u v = side u y := by
      rcases l with h|h
      · simp [side,h,c]
      rw [side_pin h hv,side_pin h hy,c]
    simp only [join,a,b,same]
    exact side_step e f
  · have z := hu 0 b
    have he : side u y = embed v.back := by rw [side_pin z hy,c]
    simp only [join,a,b,Fin.val_zero,bridge_left,← he]
    exact side_step e f
  · have hstep := bridge_step y.back y.now i
    rcases l with ⟨j,b,hj,hb⟩|⟨hi,b,hz⟩
    · simp only [join,a,b,hj,← hb,← c]
      exact hstep
    · rw [hi,bridge_right,c] at hstep
      simp only [join,a,b,side_pin hz hv,c]
      exact hstep

/-- A path of length ten to zero from each state of W. -/
def ramp (a : Fin 6) (t : ℕ) : Fin 6 :=
  let rows : List (List (Fin 6)) := [
    [0,1,2,0,1,2,0,3,4,5,0], [1,2,0,3,4,5,0,3,4,5,0],
    [2,0,1,2,0,1,2,0,1,2,0], [3,4,5,0,1,2,0,3,4,5,0],
    [4,5,0,3,4,5,0,3,4,5,0], [5,0,1,2,0,1,2,0,1,2,0]]
  (rows[a.val]?.getD [])[t]?.getD 0

theorem ramp_start : ∀ a, ramp a 0 = a := by decide +kernel
theorem ramp_end : ∀ a, ramp a 10 = 0 := by decide +kernel
theorem ramp_step : ∀ a, ∀ t : Fin 10, W (ramp a t.val) (ramp a (t.val+1)) :=
  by decide +kernel

def periodic (x : ℤ) : Fin 6 := ⟨(x%3).toNat,by omega⟩

theorem periodic_step (x : ℤ) : W (periodic x) (periodic (x+1)) := by
  have e : (periodic x = 0 ∧ periodic (x+1) = 1) ∨
      (periodic x = 1 ∧ periodic (x+1) = 2) ∨ (periodic x = 2 ∧ periodic (x+1) = 0) := by
    simp only [Fin.ext_iff,periodic]
    omega
  rcases e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide

def append (f : ℤ → Fin 6) (p x : ℤ) : Fin 6 :=
  if x < p-10 then f x else if x ≤ p then ramp (f (p-10)) (x-(p-10)).toNat
  else periodic (x-p)

theorem append_old (f : ℤ → Fin 6) {p x : ℤ} (hx : x ≤ p-10) :
    append f p x = f x := by
  rcases lt_or_eq_of_le hx with h|rfl
  · simp [append,h]
  · simp [append,ramp_start]

theorem append_new (f : ℤ → Fin 6) {p x : ℤ} (hx : p ≤ x) :
    append f p x = periodic (x-p) := by
  rcases lt_or_eq_of_le hx with h|h
  · simp [append,show ¬x < p-10 by omega,not_le.mpr h]
  subst x
  rw [append,if_neg (by omega),if_pos le_rfl, show (p-(p-10)).toNat = 10 by omega,
    ramp_end,sub_self]
  rfl

theorem append_W {f : ℤ → Fin 6} (hf : ∀ x, W (f x) (f (x+1))) (p x : ℤ) :
    W (append f p x) (append f p (x+1)) := by
  by_cases hlo : x < p-10
  · rw [append_old f hlo.le,append_old f (by omega)]
    exact hf x
  by_cases hhi : p ≤ x
  · rw [append_new f hhi,append_new f (by omega),show x+1-p = x-p+1 by omega]
    exact periodic_step _
  have e : (x+1-(p-10)).toNat = (x-(p-10)).toNat+1 := by omega
  simp only [append,if_neg hlo,if_pos (show x ≤ p by omega),
    if_neg (show ¬x+1 < p-10 by omega),if_pos (show x+1 ≤ p by omega),e]
  exact ramp_step (f (p-10)) ⟨(x-(p-10)).toNat,by omega⟩

def Spaced (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a+20 ≤ b

def Word (S : Finset ℤ) (w : ℤ → Fin 6) : Prop :=
  (∀ x, W (w x) (w (x+1))) ∧ ∀ a ∈ S, ∀ t : ℕ, t ≤ 6 → w (a+t) = third t

theorem words (S : Finset ℤ) (hs : Spaced S) : ∃ w, Word S w := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨periodic,periodic_step,by simp⟩
  | @insert p S hmax ih =>
    have hsub : Spaced S := fun a ha b hb => hs a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb)
    obtain ⟨f,hf,fg⟩ := ih hsub
    refine ⟨append f p,append_W hf p,?_⟩
    intro a ha t ht
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rw [append_new _ (by omega)]
      apply Fin.ext
      simp only [periodic,third]
      omega
    · have e := hs a (Finset.mem_insert_of_mem ha) p (Finset.mem_insert_self _ _) (hmax a ha)
      rw [append_old _ (by omega)]
      exact fg a ha t ht

end Plane
end OrientedLatticeShift

open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Plane

abbrev X := FreePart 2
abbrev V := Lattice 2
abbrev Axis := Fin 2

variable {I : Type} [Fintype I] {C : ℕ}

theorem lc_of_finite {A : Type*} [Finite A] {Y : Type*}
    {f : X → A → Y} (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have e : ∀ᶠ z in 𝓝 x, ∀ i, f z i = f x i :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h i) x
  exact e.mono fun _ he => funext he

theorem lc_post {A B : Type*} {f : X → A} (hf : IsLocallyConstant f) (p : A → B) :
    IsLocallyConstant fun x => p (f x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact ((IsLocallyConstant.iff_eventually_eq _).mp hf x).mono fun _ e => congrArg p e

theorem lc_two {A B D : Type*} {f : X → A} {g : X → B}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (p : A → B → D) :
    IsLocallyConstant fun x => p (f x) (g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hf x,
    (IsLocallyConstant.iff_eventually_eq _).mp hg x] with y h l
  rw [h,l]

theorem lc_shift {A : Type*} {f : X → A} (hf : IsLocallyConstant f) (g : V) :
    IsLocallyConstant fun x => f (translate g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact ((tr_cont g).tendsto x).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp hf (translate g x))

theorem lc_mem {A : Set X} (h : IsClopen A) :
    IsLocallyConstant (fun x : X => x ∈ A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases e : x ∈ A
  · filter_upwards [h.2.mem_nhds e] with y hy
    exact propext ⟨fun _ => e,fun _ => hy⟩
  · filter_upwards [h.1.isOpen_compl.mem_nhds e] with y hy
    exact propext ⟨fun t => (hy t).elim,fun t => (e t).elim⟩

def face (r : ℕ) (b : Bool) : ℤ := if b then r else -(r : ℤ)

def width (C : ℕ) (a : Fin C) : ℕ := 20*C + 1 + a.val

theorem width_bounds (a : Fin C) : 20*C < width C a ∧ width C a ≤ 21*C := by
  unfold width
  omega

abbrev Choice (I : Type) := I × Axis × Bool × Bool × Fin 41

/-- Each previously placed nearby square precludes at most one possible
radius for each choice of axis, two sides and small integer error. -/
theorem avoid (large : Fintype.card (Choice I) < C) (m : I → V) (r : I → ℕ) :
    ∃ a : Fin C, ∀ i j b c, 20 ≤ (face (width C a) b - (m i j + face (r i) c)).natAbs := by
  classical
  by_contra! h
  choose i j b c hh using h
  let gap (a : Fin C) := face (width C a) (b a) - (m (i a) (j a) + face (r (i a)) (c a))
  have he (a : Fin C) : (gap a).natAbs < 20 := hh a
  let ticket (a : Fin C) : Choice I :=
    (i a,j a,b a,c a,⟨(gap a+20).toNat,by have := he a; omega⟩)
  have hi : Function.Injective ticket := by
    intro a l eq
    simp only [ticket, Prod.mk.injEq,Fin.mk.injEq] at eq
    obtain ⟨ei,ej,eb,ec,eg⟩ := eq
    have e : gap a = gap l := by have := he a; have := he l; omega
    unfold gap at e
    rw [ei,ej,eb,ec] at e
    apply Fin.ext
    unfold face width at e
    cases f : b l <;> simp only [f,Bool.false_eq_true,if_false,if_true] at e <;> omega
  have hc := Fintype.card_le_of_injective ticket hi
  rw [Fintype.card_fin] at hc
  exact (Nat.not_le.mpr large) hc

noncomputable section
open Classical

/-- An arbitrary witness, with a fallback where there is none. -/
def pick {A : Type*} (a : A) (P : A → Prop) : A :=
  if h : ∃ t, P t then h.choose else a

theorem pick_spec {A : Type*} (a : A) {P : A → Prop} (h : ∃ t, P t) :
    P (pick a P) := by rw [pick,dif_pos h]; exact h.choose_spec

theorem lc_sample {A : Type*} {f : X → A} {g : X → V}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant fun x => f (translate (g x) x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hg x,
    (IsLocallyConstant.iff_eventually_eq _).mp (lc_shift hf (g x)) x] with y e h
  rw [e,h]

def nextCenter (A : Set X) (r : ℕ) (x : X) : V :=
  (pick (⟨0,by simp⟩ : Ball 2 r) fun g => translate g.val x ∈ A).val

theorem nextCenter_local {A : Set X} (ha : IsClopen A) (r : ℕ) :
    IsLocallyConstant (nextCenter A r) := by
  have e : IsLocallyConstant (fun (x : X) (g : Ball 2 r) => translate g.val x ∈ A) :=
    lc_of_finite fun g => lc_shift (lc_mem ha) _
  exact lc_post e fun p => (pick (⟨0,by simp⟩ : Ball 2 r) p).val

theorem nextCenter_eq {A : Set X} {r : ℕ} (ha : Apart (2*r) A)
    {x : X} {g : V} (hg : δ g 0 ≤ r) (hm : translate g x ∈ A) :
    nextCenter A r x = g := by
  let p : Ball 2 r → Prop := fun v => translate v.val x ∈ A
  let u := pick (⟨0,by simp⟩ : Ball 2 r) p
  have hu : translate u.val x ∈ A := pick_spec _ (P := p) ⟨⟨g,hg⟩,hm⟩
  apply apart_pair ha hu hm
  have h := δ_triangle u.val 0 g
  rw [δ_comm 0 g] at h
  have := u.property
  omega

def ApartFaces (r s : ℕ) (g : V) : Prop :=
  ∀ j b c, 20 ≤ (face r b - (g j + face s c)).natAbs

theorem reverse_faces {r s : ℕ} {g : V} (h : ApartFaces r s (-g)) :
    ApartFaces s r g := by
  intro j b c
  have e := h j c b
  rw [Pi.neg_apply] at e
  omega

def Controlled (C : ℕ) (M : I → Set X) (S : Finset I) (r : I → X → ℕ) : Prop :=
  ∀ i ∈ S, ∀ l ∈ S, i ≠ l → ∀ x ∈ M i, ∀ g, δ g 0 ≤ 100*C →
    translate g x ∈ M l → ApartFaces (r i x) (r l (translate g x)) g

theorem radii (large : Fintype.card (Choice I) < C) (M : I → Set X)
    (hm : ∀ i, IsClopen (M i) ∧ Apart (200*C) (M i)) (S : Finset I) :
    ∃ r : I → X → ℕ, (∀ i, IsLocallyConstant (r i)) ∧
      (∀ i x, 20*C < r i x ∧ r i x ≤ 21*C) ∧ Controlled C M S r := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 20*C+1,fun _ => IsLocallyConstant.const _,fun _ _ => by dsimp only; omega,?_⟩
    simp [Controlled]
  | @insert i S _ ih =>
    obtain ⟨r,hl,hb,hc⟩ := ih
    let m (x : X) (j : I) := nextCenter (M j) (100*C) x
    let v (x : X) (j : I) := r j (translate (m x j) x)
    let q (x : X) := width C (avoid large (m x) (v x)).choose
    have lm : IsLocallyConstant m := lc_of_finite fun j => nextCenter_local (hm j).1 _
    have lv : IsLocallyConstant v := lc_of_finite fun j =>
      lc_sample (hl j) (nextCenter_local (hm j).1 _)
    have lq : IsLocallyConstant q :=
      lc_two lm lv fun a b => width C (avoid large a b).choose
    have fresh (x : X) (j : I) (g : V) (hg : δ g 0 ≤ 100*C)
        (he : translate g x ∈ M j) : ApartFaces (q x) (r j (translate g x)) g := by
      have h : m x j = g :=
        nextCenter_eq (by rw [show 2*(100*C) = 200*C by omega]; exact (hm j).2) hg he
      have e : ApartFaces (q x) (v x j) (m x j) := (avoid large (m x) (v x)).choose_spec j
      unfold v at e
      rw [h] at e
      exact e
    refine ⟨fun j => if j = i then q else r j,?_,?_,?_⟩
    · intro j
      dsimp only
      split
      · exact lq
      · exact hl j
    · intro j x
      dsimp only
      split
      · exact width_bounds _
      · exact hb j x
    intro a ha b hb' hne x hx g hg hy
    dsimp only
    by_cases ai : a = i
    · subst a
      rw [if_pos rfl,if_neg hne.symm]
      exact fresh _ _ _ hg hy
    by_cases bi : b = i
    · subst b
      rw [if_neg ai,if_pos rfl]
      apply reverse_faces
      have e := fresh (translate g x) a (-g) (by rw [δ_neg]; exact hg)
        (by rw [tr_add,neg_add_cancel,tr_zero]; exact hx)
      rw [tr_add,neg_add_cancel,tr_zero] at e
      exact e
    rw [if_neg ai,if_neg bi]
    exact hc a ((Finset.mem_insert.mp ha).resolve_left ai) b
      ((Finset.mem_insert.mp hb').resolve_left bi) hne _ hx _ hg hy

structure Cover (I : Type) (C : ℕ) where
  large : 100 ≤ C
  M : I → Set X
  clopen : ∀ i, IsClopen (M i)
  far : ∀ i, Apart (200*C) (M i)
  all : ∀ x, ∃ i, x ∈ near (20*C) (M i)
  rad : I → X → ℕ
  localR : ∀ i, IsLocallyConstant (rad i)
  bounds : ∀ i x, 20*C < rad i x ∧ rad i x ≤ 21*C
  faces : ∀ i l, i ≠ l → ∀ x ∈ M i, ∀ g, δ g 0 ≤ 100*C →
    translate g x ∈ M l → ApartFaces (rad i x) (rad l (translate g x)) g

theorem exists_cover : ∃ C, Nonempty (Cover (Ball 2 10) C) := by
  let _ := Fintype.ofFinite (Ball 2 10)
  let C := Fintype.card (Choice (Ball 2 10)) + 100
  have hlarge : 100 ≤ C := by unfold C; omega
  obtain ⟨M,h,hall⟩ := palette 2 (20*C) (by omega)
  rw [show 10*(20*C) = 200*C by omega] at h
  obtain ⟨r,hr,hb,hf⟩ := radii (C := C) (by unfold C; omega) M h Finset.univ
  exact ⟨C,⟨⟨hlarge,M,fun i => (h i).1,fun i => (h i).2,hall,r,hr,hb,
    fun i j => hf i (Finset.mem_univ _) j (Finset.mem_univ _)⟩⟩⟩

namespace Cover
omit [Fintype I]
variable (D : Cover I C)

def Center (x : X) (i : I) (g : V) : Prop := translate g x ∈ D.M i
def R (x : X) (i : I) (g : V) : ℕ := D.rad i (translate g x)

theorem size (x : X) (i : I) (g : V) : 20*C < D.R x i g ∧ D.R x i g ≤ 21*C :=
  D.bounds i _

@[simp] theorem center_move (x : X) (i : I) (u g : V) :
    D.Center (translate u x) i g ↔ D.Center x i (g+u) := by
  simp [Center,tr_add]

@[simp] theorem R_move (x : X) (i : I) (u g : V) :
    D.R (translate u x) i g = D.R x i (g+u) := by
  simp [R,tr_add]

def line (x : X) (i : I) (g : V) (a : Axis) (b : Bool) : ℤ :=
  g a + face (D.R x i g) b

theorem line_move (x : X) (i : I) (a : Axis) (b : Bool) (u g : V) :
    D.line (translate u x) i g a b = D.line x i (g+u) a b - u a := by
  simp [line]
  omega

theorem gap {x : X} {i j : I} {g h : V} (hg : D.Center x i g) (hh : D.Center x j h)
    (hd : δ g h ≤ 100*C) (a : Axis) (b c : Bool) :
    D.line x i g a b = D.line x j h a c ∨
    20 ≤ (D.line x i g a b - D.line x j h a c).natAbs := by
  by_cases e : i = j
  · subst j
    have eq := apart_pair (D.far i) hg hh (show δ g h ≤ 200*C by omega)
    subst h
    have hz := D.size x i g
    have hc := D.large
    by_cases hbc : b = c
    · left; rw [hbc]
    right
    unfold line face
    cases b <;> cases c <;> simp at hbc ⊢ <;> omega
  right
  have f := D.faces _ _ e _ hg (h-g) (by rw [δ_sub,δ_comm]; exact hd)
    (by rw [tr_add,sub_add_cancel]; exact hh) a b c
  rw [tr_add,sub_add_cancel, Pi.sub_apply] at f
  unfold line R
  omega

end Cover

end

end Plane
end OrientedLatticeShift

open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Plane
noncomputable section
open Classical
variable {I : Type} {C : ℕ}

namespace Cover
variable (D : Cover I C)

def Inside (x : X) (i : I) (g : V) (a : Axis) : Prop :=
  D.line x i g a false ≤ 0 ∧ 0 < D.line x i g a true

def Contains (x : X) (i : I) (g : V) : Prop :=
  D.Center x i g ∧ ∀ a, D.Inside x i g a

def Crosses (a : Axis) (x : X) : Prop :=
  ∃ i g, D.Center x i g ∧ (∃ b, D.line x i g a b = 0) ∧
    ∀ j, j ≠ a → D.Inside x i g j

/-- A slightly wider test used close to the ends of a side. -/
def Wide (a : Axis) (x : X) : Prop :=
  ∃ i g b, D.Center x i g ∧ δ g 0 ≤ 22*C ∧ D.line x i g a b = 0

theorem narrow {x : X} {i : I} {g : V} {a : Axis}
    (h : D.Inside x i g a ∨ ∃ b, D.line x i g a b = 0) : (g a - 0).natAbs ≤ 21*C := by
  have he := D.size x i g
  unfold Inside line face at h
  rcases h with h|⟨b,h⟩
  · simp at h
    omega
  · cases b <;> simp at h <;> omega

theorem small {x : X} {i : I} {g : V} (h : D.Contains x i g) :
    δ g 0 ≤ 21*C :=
  δ_le.mpr fun a => D.narrow (Or.inl (h.2 a))

theorem exists_host (x : X) : ∃ i g, D.Contains x i g := by
  obtain ⟨i,hi⟩ := D.all x
  obtain ⟨g,hg,h⟩ := near_iff.mp hi
  refine ⟨i,g,h,?_⟩
  intro a
  have hline := δ_le.mp hg a
  have hr := D.size x i g
  rw [Pi.zero_apply] at hline
  simp [Inside,line,face]
  omega

theorem cross_small {x : X} {a : Axis} {i : I} {g : V}
    (hz : ∃ b, D.line x i g a b = 0) (hh : ∀ j, j ≠ a → D.Inside x i g j) :
    δ g 0 ≤ 21*C := by
  apply δ_le.mpr
  intro j
  by_cases e : j = a
  · subst j; exact D.narrow (Or.inr hz)
  exact D.narrow (Or.inl (hh j e))

theorem cross_wide {a : Axis} {x : X} (h : D.Crosses a x) {u : V}
    (hs : δ u 0 ≤ 6) (ha : u a = 0) : D.Wide a (translate u x) := by
  obtain ⟨i,g,hg,⟨b,hb⟩,hi⟩ := h
  refine ⟨i,g-u,b,?_,?_,?_⟩
  · simpa using hg
  · have h := D.cross_small (a := a) (i := i) (g := g) (x := x) ⟨b,hb⟩ hi
    rw [δ_sub]
    have := δ_triangle g 0 u
    rw [δ_comm 0 u] at this
    have := D.large
    omega
  · rw [line_move,sub_add_cancel,hb,ha,sub_zero]

theorem wide_of_cross {a : Axis} {x : X} (h : D.Crosses a x) : D.Wide a x := by
  simpa using D.cross_wide h (u := 0) (by simp) (by simp)

theorem wide_separated {a : Axis} {x : X} {u : V}
    (hx : D.Wide a x) (hy : D.Wide a (translate u x)) (hs : δ u 0 ≤ 12) : u a = 0 := by
  obtain ⟨i,g,b,hg,h1,hb⟩ := hx
  obtain ⟨j,h,c,hh,h2,hc⟩ := hy
  rw [center_move] at hh
  rw [line_move] at hc
  have hd : δ g (h+u) ≤ 100*C := by
    have he := δ_triangle g 0 (h+u)
    rw [δ_comm 0] at he
    have := δ_plus h u
    have := D.large
    omega
  have el := D.gap hg hh hd a b c
  have := δ_le.mp hs a
  rw [Pi.zero_apply] at this
  omega

theorem inside_parallel {a j : Axis} (hne : j ≠ a) (x : X) (i : I) (g : V) :
    D.Inside (translate (basis a) x) i g j ↔ D.Inside x i (g+basis a) j := by
  simp [Inside,line_move,basis,hne]

theorem at_edge {a : Axis} {x : X} {i : I} {g : V}
    (h : ¬ (D.Inside (translate (basis a) x) i g a ↔ D.Inside x i (g+basis a) a)) :
    ∃ b, D.line (translate (basis a) x) i g a b = 0 := by
  by_contra! hn
  have h0 := hn false
  have h1 := hn true
  simp only [Inside,line_move,show basis a a = 1 by simp [basis]] at h h0 h1
  exact h (by omega)

theorem contains_move {a : Axis} {x : X} (h : ¬D.Crosses a (translate (basis a) x))
    (i : I) (g : V) :
    D.Contains (translate (basis a) x) i g ↔ D.Contains x i (g+basis a) := by
  unfold Contains
  rw [center_move]
  apply and_congr_right
  intro hm
  have aux (hp : ∀ j, j ≠ a → D.Inside (translate (basis a) x) i g j) :
      D.Inside (translate (basis a) x) i g a ↔ D.Inside x i (g+basis a) a := by
    by_contra e
    exact h ⟨i,g,(D.center_move _ _ _ _).mpr hm,D.at_edge e,hp⟩
  constructor
  · intro hu j
    by_cases he : j = a
    · subst j; exact (aux fun l _ => hu l).mp (hu a)
    exact (D.inside_parallel he _ _ _).mp (hu j)
  · intro hu j
    by_cases he : j = a
    · subst j; exact (aux fun l hn => (D.inside_parallel hn _ _ _).mpr (hu l)).mpr (hu a)
    exact (D.inside_parallel he _ _ _).mpr (hu j)

theorem basis_small (a : Axis) : δ (basis a) 0 ≤ 1 := by
  apply δ_le.mpr
  intro b
  by_cases h : b = a <;> simp [basis,h]

theorem δ_minus (g h : V) : δ (g-h) 0 ≤ δ g 0 + δ h 0 := by
  rw [δ_sub,δ_comm h 0]
  exact δ_triangle _ _ _

theorem cross_move {a b : Axis} (hne : a ≠ b) {x : X}
    (h : ¬ D.Wide a (translate (basis a) x)) :
    D.Crosses b (translate (basis a) x) ↔ D.Crosses b x := by
  have eq (i : I) (g : V) (hg : D.Center (translate (basis a) x) i g)
      (hd : δ g 0 ≤ 22*C) (j : Axis) :
      D.Inside (translate (basis a) x) i g j ↔ D.Inside x i (g+basis a) j := by
    by_cases hj : j = a
    · subst j
      by_contra e
      obtain ⟨c,hc⟩ := D.at_edge e
      exact h ⟨i,g,c,hg,hd,hc⟩
    exact D.inside_parallel hj _ _ _
  constructor
  · rintro ⟨i,g,hg,⟨c,hc⟩,hh⟩
    have hd := D.cross_small (x := translate (basis a) x) (a := b) (i := i)
      (g := g) ⟨c,hc⟩ hh
    rw [line_move,show basis a b = 0 by simp [basis,hne.symm],sub_zero] at hc
    exact ⟨i,g+basis a,(D.center_move _ _ _ _).mp hg,⟨c,hc⟩,
      fun j hj => (eq i g hg (by omega) j).mp (hh j hj)⟩
  · rintro ⟨i,g,hg,⟨c,hc⟩,hh⟩
    have hd := D.cross_small (x := x) (a := b) (i := i) (g := g) ⟨c,hc⟩ hh
    have ht : δ (g-basis a) 0 ≤ 22*C := by
      have := δ_minus g (basis a)
      have := basis_small a
      have := D.large
      omega
    have hm : D.Center (translate (basis a) x) i (g-basis a) := by simpa using hg
    refine ⟨i,g-basis a,hm,⟨c,?_⟩,?_⟩
    · rw [line_move,sub_add_cancel,hc,show basis a b = 0 by simp [basis,hne.symm],sub_zero]
    intro j hj
    apply (eq _ _ hm ht j).mpr
    rw [sub_add_cancel]
    exact hh j hj

variable [Fintype I]

theorem locally_fixed (x : X) (N : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i g, δ g 0 ≤ N →
      (D.Center y i g ↔ D.Center x i g) ∧ D.R y i g = D.R x i g := by
  have all : ∀ᶠ y in 𝓝 x, ∀ i, ∀ g : Ball 2 N,
      (D.Center y i g.val ↔ D.Center x i g.val) ∧ D.R y i g.val = D.R x i g.val := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_shift (lc_mem (D.clopen i)) g.val) x,
      (IsLocallyConstant.iff_eventually_eq _).mp (lc_shift (D.localR i) g.val) x] with y e r
    exact ⟨Iff.of_eq e,r⟩
  exact all.mono fun _ h i g hg => h i ⟨g,hg⟩

theorem cross_local (a : Axis) : IsLocallyConstant (D.Crosses a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [D.locally_fixed x (21*C)] with y hy
  apply propext
  constructor
  · rintro ⟨i,g,hg,hz,h⟩
    obtain ⟨e,f⟩ := hy i g (D.cross_small hz h)
    exact ⟨i,g,e.mp hg,by simpa only [line,← f] using hz,by simpa only [Inside,line,← f] using h⟩
  · rintro ⟨i,g,hg,hz,h⟩
    obtain ⟨e,f⟩ := hy i g (D.cross_small hz h)
    exact ⟨i,g,e.mpr hg,by simpa only [line,f] using hz,by simpa only [Inside,line,f] using h⟩

def Present (x : X) (i : I) : Prop := ∃ g, D.Contains x i g

theorem present_local : IsLocallyConstant D.Present := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [D.locally_fixed x (21*C)] with y hy
  funext i
  apply propext
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨e,f⟩ := hy i g (D.small h)
    exact ⟨g,e.mp h.1,by simpa only [Inside,line,← f] using h.2⟩
  · rintro ⟨g,h⟩
    obtain ⟨e,f⟩ := hy i g (D.small h)
    exact ⟨g,e.mpr h.1,by simpa only [Inside,line,f] using h.2⟩

section
variable [Nonempty I]

def index (x : X) := pick (Classical.arbitrary I) (D.Present x)

omit [Fintype I] in
theorem has_index (x : X) : D.Present x (D.index x) :=
  pick_spec _ (D.exists_host x)

def owner (x : X) : V := nextCenter (D.M (D.index x)) (100*C) x

omit [Fintype I] in
theorem owner_eq {x : X} {g : V} (h : D.Contains x (D.index x) g) : D.owner x = g :=
  nextCenter_eq (by rw [show 2*(100*C) = 200*C by omega];exact D.far _)
    (show δ g 0 ≤ 100*C by have := D.small h; omega) h.1

omit [Fintype I] in
theorem owner_small (x : X) : δ (D.owner x) 0 ≤ 21*C := by
  obtain ⟨g,h⟩ := D.has_index x
  rw [D.owner_eq h]
  exact D.small h

omit [Fintype I] in
theorem owner_move {a : Axis} {x : X} (h : ¬ D.Crosses a (translate (basis a) x)) :
    D.owner (translate (basis a) x) = D.owner x - basis a := by
  have hp : D.Present (translate (basis a) x) = D.Present x := by
    funext i
    apply propext
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨_,(D.contains_move h i g).mp hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨g-basis a,(D.contains_move h i _).mpr (by rw [sub_add_cancel]; exact hg)⟩
  have hi : D.index (translate (basis a) x) = D.index x := by unfold index; rw [hp]
  obtain ⟨g,hg⟩ := D.has_index x
  rw [D.owner_eq hg]
  apply D.owner_eq
  rw [hi,D.contains_move h,sub_add_cancel]
  exact hg

theorem owner_local : IsLocallyConstant D.owner := by
  have hi : IsLocallyConstant D.index := lc_post D.present_local (pick (Classical.arbitrary I))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hi x,
    (IsLocallyConstant.iff_eventually_eq _).mp (nextCenter_local
      (D.clopen (D.index x)) (100*C)) x] with y e f
  unfold owner
  rw [e,f]

end

def Anchors (a : Axis) (x : X) : Set ℤ :=
  {z | ∃ i g b, D.Center x i g ∧ δ g 0 ≤ 45*C ∧ D.line x i g a b = z}

theorem anchors_finite (a : Axis) (x : X) : (D.Anchors a x).Finite := by
  let f (e : I × Ball 2 (45*C) × Bool) := D.line x e.1 e.2.1.val a e.2.2
  apply (Set.finite_range f).subset
  rintro z ⟨i,g,b,_,hg,hz⟩
  exact ⟨(i,⟨g,hg⟩,b),hz⟩

def cuts (a : Axis) (x : X) := (D.anchors_finite a x).toFinset

theorem mem_cuts {a : Axis} {x : X} {z : ℤ} :
    z ∈ D.cuts a x ↔ z ∈ D.Anchors a x := Set.Finite.mem_toFinset _

theorem cuts_spaced (a : Axis) (x : X) : Spaced (D.cuts a x) := by
  intro l hl r hr e
  obtain ⟨i,g,b,hg,h1,rfl⟩ := D.mem_cuts.mp hl
  obtain ⟨j,h,c,hh,h2,rfl⟩ := D.mem_cuts.mp hr
  have hs : δ g h ≤ 100*C := by
    have he := δ_triangle g 0 h
    rw [δ_comm 0 h] at he
    omega
  have := D.gap hg hh hs a b c
  omega

theorem cuts_local (a : Axis) : IsLocallyConstant (D.cuts a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [D.locally_fixed x (45*C)] with y hy
  ext z
  rw [mem_cuts,mem_cuts]
  constructor
  · rintro ⟨i,g,b,hg,hs,hz⟩
    obtain ⟨e,f⟩ := hy i g hs
    exact ⟨i,g,b,e.mp hg,hs,by simpa only [line,← f] using hz⟩
  · rintro ⟨i,g,b,hg,hs,hz⟩
    obtain ⟨e,f⟩ := hy i g hs
    exact ⟨i,g,b,e.mpr hg,hs,by simpa only [line,f] using hz⟩

def chart (a : Axis) (x : X) := (words _ (D.cuts_spaced a x)).choose

theorem chart_valid (a : Axis) (x : X) : Word (D.cuts a x) (D.chart a x) :=
  (words _ (D.cuts_spaced a x)).choose_spec

theorem chart_local (a : Axis) : IsLocallyConstant (D.chart a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (D.cuts_local a) x] with y e
  unfold chart
  congr 1
  exact congrArg Word e

variable [Nonempty I]

/-- The word of an owner is read in coordinates centered at that owner. -/
def symbol (a : Axis) (x : X) : Fin 6 :=
  D.chart a (translate (D.owner x) x) (-(D.owner x a))

theorem symbol_local (a : Axis) : IsLocallyConstant (D.symbol a) :=
  lc_two (lc_sample (D.chart_local a) D.owner_local) D.owner_local fun w g => w (-(g a))

omit [Nonempty I] in
theorem chart_pin {a : Axis} {x : X} (hw : D.Wide a x) {u : V} (hu : δ u 0 ≤ 22*C)
    {t : ℕ} (ht : t ≤ 6) : D.chart a (translate u x) (-(u a)+t) = third t := by
  obtain ⟨i,g,b,hg,hs,hb⟩ := hw
  apply (D.chart_valid a _).2 _ _ t ht
  apply D.mem_cuts.mpr
  refine ⟨i,g-u,b,by simpa using hg,?_,?_⟩
  · have := δ_minus g u
    omega
  · rw [line_move,sub_add_cancel,hb,zero_sub]

theorem symbol_pin {a : Axis} {x : X} (hw : D.Wide a x)
    {u : V} (hu : δ u 0 ≤ 12) {t : ℕ} (ht : t ≤ 6) (he : u a = t) :
    D.symbol a (translate u x) = third t := by
  let g := D.owner (translate u x)
  have hs : δ (g+u) 0 ≤ 22*C := by
    have hg : δ g 0 ≤ 21*C := D.owner_small _
    have := δ_plus g u
    have := D.large
    omega
  unfold symbol
  rw [tr_add,show -(D.owner (translate u x) a) = -((g+u) a) + t by
    rw [Pi.add_apply,he]; unfold g; omega]
  exact D.chart_pin hw (by omega) ht

theorem symbol_step (a : Axis) (x : X) :
    W (D.symbol a x) (D.symbol a (translate (basis a) x)) := by
  let g := D.owner x
  have e := (D.chart_valid a (translate g x)).1 (-(g a))
  by_cases h : D.Crosses a (translate (basis a) x)
  · have hw := D.wide_of_cross h
    have z : D.symbol a (translate (basis a) x) = 0 := by
      simpa [third] using D.symbol_pin hw (u := 0) (by simp) (t := 0) (by decide) (by simp)
    have hs : δ (g-basis a) 0 ≤ 22*C := by
      have hg : δ g 0 ≤ 21*C := D.owner_small _
      have := δ_minus g (basis a)
      have := basis_small a
      have := D.large
      omega
    have w := D.chart_pin hw (u := g-basis a) (by omega) (t := 0) (by decide)
    rw [tr_add,sub_add_cancel,Pi.sub_apply,show basis a a = 1 by simp [basis],
      show -(g a-1)+(↑(0 : ℕ) : ℤ) = -(g a)+1 by omega] at w
    rw [z]
    rw [w] at e
    exact e
  · unfold symbol
    rw [D.owner_move h,tr_add,sub_add_cancel,Pi.sub_apply,show basis a a = 1 by simp [basis],
      show -(D.owner x a-1) = -D.owner x a+1 by omega]
    exact e

theorem symbol_constant {a b : Axis} (hne : a ≠ b) {x : X}
    (h : ¬D.Crosses a (translate (basis a) x)) :
    D.symbol b x = D.symbol b (translate (basis a) x) := by
  unfold symbol
  rw [D.owner_move h,tr_add,sub_add_cancel,Pi.sub_apply,
    show basis a b = 0 by simp [basis,hne.symm],sub_zero]

end Cover
end

end Plane
end OrientedLatticeShift

open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Plane
noncomputable section
open Classical
variable {I : Type} {C : ℕ}

namespace Cover
variable (D : Cover I C)

/-- Look back n steps along one coordinate. -/
def back (a : Axis) (n : ℕ) (x : X) := translate (-(n • basis a)) x

@[simp] theorem back_zero (a : Axis) (x : X) : back a 0 x = x := by simp [back]

theorem back_tr (a b : Axis) (n : ℕ) (x : X) :
    back b n (translate (basis a) x) = translate (basis a) (back b n x) := by
  simp only [back,tr_add,add_comm (basis a)]

theorem back_succ (a : Axis) (n : ℕ) (x : X) :
    back a (n+1) (translate (basis a) x) = back a n x := by
  rw [back,tr_add,back,add_smul,one_smul]
  congr 1
  abel

theorem back_restore (a : Axis) (n : ℕ) (x : X) :
    translate (n • basis a) (back a n x) = x := by
  rw [back,tr_add,add_neg_cancel,tr_zero]

theorem basis_times (a : Axis) (n : ℕ) : δ (n • basis a) 0 ≤ n := by
  apply δ_le.mpr
  intro b
  by_cases h : b = a <;> simp [basis,h]

theorem single {a : Axis} {x : X} {s t : ℕ} (hs : D.Crosses a (back a s x))
    (ht : D.Crosses a (back a t x)) (es : s ≤ 6) (et : t ≤ 6) : s = t := by
  let u := s • basis a - t • basis a
  have he : translate u (back a s x) = back a t x := by
    rw [back,tr_add,back]
    congr 1
    unfold u
    abel
  have h : δ u 0 ≤ 12 := (δ_minus _ _).trans
    ((Nat.add_le_add (basis_times a s) (basis_times a t)).trans (by omega))
  rw [← he] at ht
  have e := D.wide_separated (D.wide_of_cross hs) (D.wide_of_cross ht) h
  simp [u,basis] at e
  omega

def slot (a : Axis) (x : X) : Option (Fin 6) :=
  if h : ∃ i : Fin 6, D.Crosses a (back a i.val x) then some h.choose else none

theorem slot_some {a : Axis} {x : X} {i : Fin 6} :
    D.slot a x = some i ↔ D.Crosses a (back a i.val x) := by
  unfold slot
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    exact fun he => Fin.ext (D.single h.choose_spec he (by omega) (by omega))
  next h => exact ⟨by simp,fun he => (h ⟨i,he⟩).elim⟩

theorem slot_none {a : Axis} {x : X} :
    D.slot a x = none ↔ ∀ i : Fin 6, ¬D.Crosses a (back a i.val x) := by
  constructor
  · intro h i e
    rw [D.slot_some.mpr e] at h
    contradiction
  intro h
  cases e : D.slot a x with
  | none => rfl
  | some i => exact (h i (D.slot_some.mp e)).elim

theorem no_new {a : Axis} {x : X} (h : ¬D.Crosses a (translate (basis a) x))
    (e : D.slot a x = none) : D.slot a (translate (basis a) x) = none := by
  apply D.slot_none.mpr
  rintro ⟨_|n,hn⟩
  · simpa using h
  rw [Fin.val_mk,back_succ]
  exact D.slot_none.mp e ⟨n,by omega⟩

variable [Fintype I] [Nonempty I]

theorem old_symbol {a b : Axis} (hne : a ≠ b) {x : X} {n : ℕ} (hn : n < 6)
    (h : D.Crosses a (back a n x)) :
    D.symbol b (back a 6 (translate (basis a) x)) = D.symbol b (back a 6 x) ∨ n = 5 := by
  by_cases e : n = 5
  · exact Or.inr e
  left
  rw [back_tr]
  symm
  apply D.symbol_constant hne
  intro he
  rw [← back_tr,show 6 = 5+1 by decide,back_succ] at he
  exact e (D.single h he hn.le (by decide))

def data (a b : Axis) (x : X) : Band :=
  ⟨D.symbol a x,D.symbol a (back b 6 x),D.slot a x⟩

theorem pin_pair {a b : Axis} (hne : a ≠ b) {x : X} {n : ℕ} (hn : n ≤ 6)
    (h : D.Crosses a (back a n x)) :
    D.symbol a x = third n ∧ D.symbol a (back b 6 x) = third n := by
  have basic {z : X} (e : D.Wide a (back a n z)) : D.symbol a z = third n := by
    have he := D.symbol_pin e (u := n • basis a)
      ((basis_times a n).trans (by omega)) hn (by simp [basis])
    rw [back_restore] at he
    exact he
  refine ⟨basic (D.wide_of_cross h),basic ?_⟩
  have eq : back a n (back b 6 x) = back b 6 (back a n x) := by
    simp only [back,tr_add,add_comm (-(n • basis a))]
  rw [eq,back]
  apply D.cross_wide h
  · rw [δ_neg]; exact basis_times b 6
  · simp [basis,hne]

theorem pinned {a b : Axis} (hne : a ≠ b) (x : X) : Pinned (D.data a b x) :=
  fun i hi => D.pin_pair hne (x := x) (n := i.val) (by omega) (D.slot_some.mp hi)

theorem transverse_pin {a b : Axis} (hne : a ≠ b) {x : X} {n : ℕ} (hn : n ≤ 6)
    (h : D.Wide a (back b n x)) :
    D.symbol a x = 0 ∧ D.symbol a (back b 6 x) = 0 := by
  constructor
  · have he := D.symbol_pin h (u := n • basis b)
      ((basis_times b n).trans (by omega)) (t := 0) (by decide) (by simp [basis,hne])
    rw [back_restore] at he
    exact he
  · let u := n • basis b - 6 • basis b
    have hu : δ u 0 ≤ 12 := (δ_minus _ _).trans
      ((Nat.add_le_add (basis_times b n) (basis_times b 6)).trans (by omega))
    have he := D.symbol_pin h hu (t := 0) (by simp) (by simp [u,basis,hne])
    have eq : translate u (back b n x) = back b 6 x := by
      rw [back,tr_add,back]
      congr 1
      unfold u
      abel
    rw [eq] at he
    exact he

theorem no_change {a b : Axis} (hne : a ≠ b) (x : X) :
    D.slot b x = D.slot b (translate (basis a) x) ∨
      (D.symbol a (translate (basis a) x) = 0 ∧
        D.symbol a (back b 6 (translate (basis a) x)) = 0) := by
  by_cases he : ∃ n : Fin 6, D.Wide a (back b n.val (translate (basis a) x))
  · obtain ⟨n,hn⟩ := he
    exact Or.inr (D.transverse_pin hne (by omega) hn)
  left
  have e (n : Fin 6) : D.Crosses b (back b n.val (translate (basis a) x)) ↔
      D.Crosses b (back b n.val x) := by
    rw [back_tr]
    exact D.cross_move hne fun h => he ⟨n,by rw [back_tr]; exact h⟩
  cases h : D.slot b x with
  | none =>
    symm
    exact D.slot_none.mpr fun i hi => D.slot_none.mp h i ((e i).mp hi)
  | some i => exact (D.slot_some.mpr ((e i).mpr (D.slot_some.mp h))).symm

theorem enter {a b : Axis} (hne : a ≠ b) {x : X}
    (h : D.Crosses a (translate (basis a) x)) :
    D.symbol b x = D.symbol b (back a 6 (translate (basis a) x)) := by
  let y := translate (basis a) x
  have start : D.Crosses a (back a 0 y) := by rw [back_zero]; exact h
  have eq (m : ℕ) (hm : m < 6) :
      D.symbol b x = D.symbol b (back a (m+1) y) := by
    induction m with
    | zero => rw [show y = translate (basis a) x from rfl,back_succ,back_zero]
    | succ m ih =>
      apply (ih (by omega)).trans
      have he : translate (basis a) (back a (m+1+1) y) = back a (m+1) y := by
        rw [← back_tr,back_succ]
      have hc : ¬D.Crosses a (translate (basis a) (back a (m+1+1) y)) := by
        rw [he]
        intro hc
        have := D.single start hc (by decide) hm.le
        omega
      rw [← he]
      exact (D.symbol_constant hne hc).symm
  exact eq 5 (by decide)

theorem regular {a b : Axis} (hne : a ≠ b) (x : X) :
    RegularStep (D.data a b x) (D.data b a x) (D.data a b (translate (basis a) x))
      (D.data b a (translate (basis a) x)) := by
  let y := translate (basis a) x
  unfold RegularStep data
  dsimp only
  by_cases h : D.Crosses a y
  · have hz : D.Crosses a (back a 0 y) := by rw [back_zero]; exact h
    have none : D.slot a x = none := by
      apply D.slot_none.mpr
      intro i hi
      have he : D.Crosses a (back a (i.val+1) y) := by
        unfold y
        rw [back_succ]
        exact hi
      have := D.single hz he (by decide) (by omega)
      omega
    exact Or.inr (Or.inl ⟨none,D.slot_some.mpr hz,D.enter hne h⟩)
  have eq := D.symbol_constant hne h
  cases hs : D.slot a x with
  | none => exact Or.inl ⟨rfl,D.no_new h hs,eq,D.no_change hne x⟩
  | some i =>
    refine Or.inr (Or.inr ⟨i,rfl,eq,?_⟩)
    have hi := D.slot_some.mp hs
    have he : D.Crosses a (back a (i.val+1) y) := by
      unfold y
      rw [back_succ]
      exact hi
    by_cases small : i.val+1 < 6
    · left
      refine ⟨⟨i.val+1,small⟩,D.slot_some.mpr he,rfl,?_⟩
      exact ((D.old_symbol hne i.isLt hi).resolve_right (by omega)).symm
    right
    have last : i.val+1 = 6 := by omega
    rw [last] at he
    refine ⟨last,D.slot_none.mpr ?_,?_⟩
    · intro j hj
      have := D.single he hj (by decide) (by omega)
      omega
    · exact D.pin_pair hne le_rfl he

theorem step {a b : Axis} (hne : a ≠ b) (x : X) :
    R7 (join (D.data a b x) (D.data b a x))
      (join (D.data a b (translate (basis a) x)) (D.data b a (translate (basis a) x))) := by
  apply join_step (D.symbol_step a x) _ (D.pinned hne.symm x)
    (D.pinned hne _) (D.pinned hne.symm _) (D.regular hne x)
  change W (D.symbol a (back b 6 x)) (D.symbol a (back b 6 (translate (basis a) x)))
  rw [back_tr]
  exact D.symbol_step a _

omit [Nonempty I] in
theorem slot_local (a : Axis) : IsLocallyConstant (D.slot a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have e : ∀ᶠ y in 𝓝 x, ∀ i : Fin 6,
      D.Crosses a (back a i.val y) ↔ D.Crosses a (back a i.val x) :=
    eventually_all.mpr fun i => ((IsLocallyConstant.iff_eventually_eq _).mp
      (lc_shift (D.cross_local a) (-(i.val • basis a))) x).mono fun _ he => Iff.of_eq he
  filter_upwards [e] with y he
  cases h : D.slot a x with
  | none => exact D.slot_none.mpr fun i hi => D.slot_none.mp h i ((he i).mp hi)
  | some i => exact D.slot_some.mpr ((he i).mpr (D.slot_some.mp h))

theorem data_local (a b : Axis) : IsLocallyConstant (D.data a b) :=
  lc_two (lc_two (D.symbol_local a) (lc_shift (D.symbol_local a) (-(6 • basis b))) Prod.mk)
    (D.slot_local a) (fun p t => Band.mk p.1 p.2 t)

include D in
theorem colors : ContinuousTo 2 R7 := by
  let f (x : X) := join (D.data 0 1 x) (D.data 1 0 x)
  have hl : IsLocallyConstant f := lc_two (D.data_local 0 1) (D.data_local 1 0) join
  refine ⟨f,hl.continuous,?_⟩
  rintro x _ ⟨i,rfl⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · exact D.step (show (0 : Axis) ≠ 1 by decide) x
  · have he (z : X) : f z = join (D.data 1 0 z) (D.data 0 1 z) :=
      join_comm (D.pinned (by decide) _) (D.pinned (by decide) _)
    rw [he,he]
    exact D.step (show (1 : Axis) ≠ 0 by decide) x

end Cover
end
end Plane

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution : ContinuousTo 2 R7 := by
  obtain ⟨C,⟨D⟩⟩ := Plane.exists_cover
  let _ := Fintype.ofFinite (Ball 2 10)
  let _ : Nonempty (Ball 2 10) := ⟨⟨0,by simp⟩⟩
  exact D.colors
