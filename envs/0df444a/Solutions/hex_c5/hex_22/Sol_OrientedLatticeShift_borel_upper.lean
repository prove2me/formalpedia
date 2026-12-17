-- Prove2me | solution 1 for OrientedLatticeShift.borel_upper
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T05:26:02.915384+00:00
-- url     : https://prove2.me/submissions/c08d6931-c6f6-4077-8edb-51c962c19b3a

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false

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

open Set Filter OrientedLatticeShift.Grid
open scoped Topology Fin.CommRing

namespace OrientedLatticeShift
namespace Phases

noncomputable section
variable {d : ℕ}

/- At scale n, replace the slow correction to the affine height by a constant
near each marker. The cap has the desired slope, so taking minima and maxima
preserves the slope bound. -/

def rad : ℕ → ℕ
  | 0 => 32
  | n+1 => 64 * rad n

theorem rad_gt (n : ℕ) : n < rad n := by
  induction n with
  | zero => simp [rad]
  | succ n ih => rw [rad]; omega

theorem rad_pos (n : ℕ) : 0 < rad n := lt_of_le_of_lt (Nat.zero_le _) (rad_gt _)

def slope (n : ℕ) : ℚ := 8 / (rad n : ℚ)

theorem slope_pos (n : ℕ) : 0 < slope n := by
  have h := rad_pos n
  unfold slope
  positivity

theorem slope_rad (n : ℕ) : slope n * (rad n : ℚ) = 8 :=
  div_mul_cancel₀ _ (by exact_mod_cast (rad_pos n).ne')

theorem slope_step (n : ℕ) : 64 * slope (n+1) = slope n := by
  unfold slope
  rw [rad]
  push_cast
  have h : (rad n : ℚ) ≠ 0 := by exact_mod_cast (rad_pos n).ne'
  field_simp

def Slow (n : ℕ) (f : Lattice d → ℚ) : Prop :=
  ∀ g h, f g ≤ f h + 2 * slope n * δ g h

def drift (g : Lattice d) : ℚ := (3 / 2 : ℚ) * ∑ i, (g i : ℚ)

theorem drift_add (g h : Lattice d) : drift (g+h) = drift g + drift h := by
  simp only [drift, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, mul_add]

@[simp] theorem drift_zero : drift (0 : Lattice d) = 0 := by simp [drift]

theorem drift_basis (i : Fin d) : drift (basis i) = 3/2 := by
  simp [drift, basis, apply_ite Int.cast]

theorem δ_basis (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

def index (f : Lattice d → ℚ) (m : Lattice d) : ℤ :=
  ⌊(f m + drift m - 1) / 5⌋

def plateau (f : Lattice d → ℚ) (m : Lattice d) : ℚ :=
  5 * index f m - drift m

theorem plateau_bound (f : Lattice d → ℚ) (m : Lattice d) :
    f m - 6 ≤ plateau f m ∧ plateau f m ≤ f m - 1 := by
  unfold plateau index
  have h := Int.floor_le ((f m + drift m - 1) / 5)
  have h' := Int.lt_floor_add_one ((f m + drift m - 1) / 5)
  constructor <;> linarith

def trim (n : ℕ) (f : Lattice d → ℚ) (m g : Lattice d) : ℚ :=
  max (f g - 32 + slope n * δ g m) (min (f g) (plateau f m))

theorem trim_inside {n : ℕ} {g m : Lattice d} (h : δ g m ≤ 4 * rad n)
    (f : Lattice d → ℚ) : trim n f m g ≤ f g := by
  have he : (δ g m : ℚ) ≤ 4 * (rad n : ℚ) := by exact_mod_cast h
  apply max_le _ (min_le_left _ _)
  linarith [mul_le_mul_of_nonneg_left he (slope_pos n).le,slope_rad n]

theorem trim_outside {n : ℕ} {g m : Lattice d} (h : 4 * rad n ≤ δ g m)
    (f : Lattice d → ℚ) : f g ≤ trim n f m g := by
  have he : 4 * (rad n : ℚ) ≤ δ g m := by exact_mod_cast h
  apply le_trans _ (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_left he (slope_pos n).le,slope_rad n]

theorem trim_core {n : ℕ} {f : Lattice d → ℚ} (hf : Slow (n+1) f)
    {g m : Lattice d} (h : δ g m ≤ 3 * rad n) :
    trim n f m g = plateau f m := by
  have he : (δ g m : ℚ) ≤ 3 * (rad n : ℚ) := by exact_mod_cast h
  have h₁ : slope n * δ g m ≤ 24 := by
    linarith [mul_le_mul_of_nonneg_left he (slope_pos n).le,slope_rad n]
  have h₂ : 2 * slope (n+1) * δ g m ≤ 1 := by
    rw [← slope_step n] at h₁
    linarith
  have hm := hf m g
  rw [δ_comm] at hm
  obtain ⟨hlo,hhi⟩ := plateau_bound f m
  unfold trim
  rw [min_eq_right (by linarith : plateau f m ≤ f g)]
  exact max_eq_right (by linarith [hf g m])

theorem slow_weaken {n : ℕ} {f : Lattice d → ℚ} (hf : Slow (n+1) f) (g h : Lattice d) :
    f g ≤ f h + slope n * δ g h := by
  apply le_trans (hf g h)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [slope_step n,slope_pos (n+1)]

theorem trim_slow {n : ℕ} {f : Lattice d → ℚ} (hf : Slow (n+1) f)
    (m : Lattice d) : Slow n (trim n f m) := by
  intro g h
  have he : (δ g m : ℚ) ≤ (δ g h : ℚ) + δ h m := by
    exact_mod_cast δ_triangle g h m
  have hs : 0 ≤ 2 * slope n * δ g h := by have := slope_pos n; positivity
  unfold trim
  apply max_le
  · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    linarith [slow_weaken hf g h,mul_le_mul_of_nonneg_left he (slope_pos n).le]
  · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    rw [← min_add_add_right]
    apply le_min
    · exact (min_le_left _ _).trans (by linarith [slow_weaken hf g h])
    · exact (min_le_right _ _).trans (le_add_of_nonneg_right hs)

/-- One color class of markers at all scales. -/
structure System (d : ℕ) where
  M : ℕ → Set (FreePart d)
  clop : ∀ n, IsClopen (M n)
  sep : ∀ n, Apart (10 * rad n) (M n)

variable (S : System d)

def Hit (x : FreePart d) (n : ℕ) (g m : Lattice d) : Prop :=
  δ g m ≤ 4 * rad n ∧ translate m x ∈ S.M n

theorem unique_hit {S : System d} {x : FreePart d} {n : ℕ} {g m k : Lattice d}
    (hm : Hit S x n g m) (hk : Hit S x n g k) : m = k := by
  apply apart_pair (S.sep n) hm.2 hk.2
  have h := δ_triangle m g k
  rw [δ_comm m g] at h
  have := hm.1
  have := hk.1
  omega

open Classical in
def reset (x : FreePart d) (n : ℕ) (f : Lattice d → ℚ) (g : Lattice d) : ℚ :=
  if h : ∃ m, Hit S x n g m then trim n f h.choose g else f g

variable {S}
variable {x : FreePart d} {n : ℕ} {f : Lattice d → ℚ} {g m : Lattice d}

theorem reset_hit (hm : Hit S x n g m) (f : Lattice d → ℚ) :
    reset S x n f g = trim n f m g := by
  have e : ∃ t, Hit S x n g t := ⟨m,hm⟩
  rw [reset,dif_pos e, unique_hit e.choose_spec hm]

theorem reset_miss (hm : ¬∃ m, Hit S x n g m) (f : Lattice d → ℚ) :
    reset S x n f g = f g := by rw [reset,dif_neg hm]

theorem reset_le (S : System d) (x : FreePart d) (n : ℕ) (f : Lattice d → ℚ)
    (g : Lattice d) : reset S x n f g ≤ f g := by
  unfold reset
  split
  next h => exact trim_inside h.choose_spec.1 _
  next => exact le_refl _

theorem reset_slow (S : System d) (x : FreePart d) (hf : Slow (n+1) f) :
    Slow n (reset S x n f) := by
  intro g h
  by_cases he : ∃ m, Hit S x n h m
  · obtain ⟨m,hm⟩ := he
    rw [reset_hit hm]
    apply le_trans _ (trim_slow hf m g h)
    by_cases hg : δ g m ≤ 4 * rad n
    · exact le_of_eq (reset_hit (show Hit S x n g m from ⟨hg,hm.2⟩) _)
    exact (reset_le _ _ _ _ _).trans (trim_outside (le_of_not_ge hg) _)
  · rw [reset_miss he]
    have hp : 0 ≤ slope n * δ g h := by have := slope_pos n; positivity
    exact (reset_le _ _ _ _ _).trans (by linarith [slow_weaken hf g h])

theorem reset_core (hf : Slow (n+1) f) (hm : translate m x ∈ S.M n)
    (hg : δ g m ≤ 3 * rad n) : reset S x n f g = plateau f m := by
  rw [reset_hit (show Hit S x n g m from ⟨by omega,hm⟩)]
  exact trim_core hf hg

/-- Apply layers n−1 down to 0, in that order. -/
def descend (S : System d) (x : FreePart d) : ℕ → (Lattice d → ℚ) → Lattice d → ℚ
  | 0, f => f
  | n + 1, f => descend S x n (reset S x n f)

theorem descend_slow (S : System d) (x : FreePart d) (hf : Slow n f) :
    Slow 0 (descend S x n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (reset_slow S x hf)

/-- A finite construction can be split at any intermediate layer. -/
theorem split_levels (S : System d) (x : FreePart d) {N : ℕ} (hN : n ≤ N)
    (hf : Slow N f) :
    ∃ p, Slow n p ∧ descend S x N f = descend S x n p := by
  induction N,hN using Nat.le_induction generalizing f with
  | base => exact ⟨f,hf,rfl⟩
  | succ N _ ih => exact ih (reset_slow S x hf)

def tint (f : Lattice d → ℚ) (g : Lattice d) : Fin 5 :=
  Int.cast ⌊f g + drift g⌋

theorem tint_arc (hf : Slow 0 f) (i : Fin d) : P5 (tint f 0) (tint f (basis i)) := by
  have hs : slope 0 = 1/4 := by norm_num [slope,rad]
  have hu := hf (basis i) 0
  have hl := hf 0 (basis i)
  rw [δ_comm] at hl
  rw [hs] at hu hl
  have hb : (δ (basis i) 0 : ℚ) ≤ 1 := by exact_mod_cast δ_basis i
  have hlo : ⌊f 0⌋ + 1 ≤ ⌊f (basis i) + 3/2⌋ := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  have hhi : ⌊f (basis i) + 3/2⌋ ≤ ⌊f 0⌋ + 2 := by
    rw [← Int.floor_add_intCast (f 0) 2]
    exact Int.floor_mono (by push_cast; linarith)
  unfold tint
  rw [drift_zero,add_zero,drift_basis]
  have he : ⌊f (basis i) + 3/2⌋ = ⌊f 0⌋ + 1 ∨
      ⌊f (basis i) + 3/2⌋ = ⌊f 0⌋ + 2 := by omega
  rcases he with e|e
  · left
    rw [e,Int.cast_add,Int.cast_one]
  · right
    rw [e,Int.cast_add,Int.cast_ofNat]

def chart (S : System d) (x : FreePart d) (N : ℕ) : Lattice d → ℚ :=
  descend S x N (fun _ => 0)

def approx (S : System d) (N : ℕ) (x : FreePart d) : Fin 5 :=
  tint (chart S x N) 0

theorem zero_slow (n : ℕ) : Slow (d := d) n (fun _ => 0) := by
  intro g h
  have := slope_pos n
  rw [zero_add]
  positivity

def bias (t : Lattice d) (k : ℤ) : ℚ := 5 * (k : ℚ) - drift t

theorem plateau_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (e : p (m+t) = q m + bias t k) :
    plateau p (m+t) = plateau q m + bias t k := by
  have ei : index p (m+t) = index q m + k := by
    unfold index
    rw [e,drift_add,← Int.floor_add_intCast]
    congr 1
    unfold bias
    ring
  unfold plateau
  rw [ei,drift_add,Int.cast_add]
  unfold bias
  ring

theorem trim_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (em : p (m+t) = q m + bias t k) (eg : p (g+t) = q g + bias t k) :
    trim n p (m+t) (g+t) = trim n q m g + bias t k := by
  unfold trim
  rw [eg, plateau_shift em,δ_add,min_add_add_right,
    show q g + bias t k - 32 + slope n * (δ g m : ℚ) =
      q g - 32 + slope n * (δ g m : ℚ) + bias t k by ring, max_add_add_right]

theorem hit_shift (t : Lattice d) :
    Hit S (translate t x) n g m ↔ Hit S x n (g+t) (m+t) := by
  simp only [Hit,δ_add,tr_add]

theorem reset_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (he : ∀ u, δ u 0 ≤ rad (n+1) → p (u+t) = q u + bias t k)
    (hg : δ g 0 ≤ rad n) :
    reset S x n p (g+t) = reset S (translate t x) n q g + bias t k := by
  have eg := he g (by rw [rad]; omega)
  by_cases hm : ∃ m, Hit S (translate t x) n g m
  · obtain ⟨m,hm⟩ := hm
    have em := he m (by
      rw [rad]
      have hh := hm.1
      have ht := δ_triangle m g 0
      rw [δ_comm m g] at ht
      omega)
    rw [reset_hit ((hit_shift t).mp hm),reset_hit hm,trim_shift em eg]
  · have hm' : ¬∃ m, Hit S x n (g+t) m := by
      rintro ⟨m,h⟩
      apply hm
      exact ⟨m-t,(hit_shift t).mpr (by rw [sub_add_cancel]; exact h)⟩
    rw [reset_miss hm',reset_miss hm,eg]

theorem descend_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (he : ∀ u, δ u 0 ≤ rad n → p (u+t) = q u + bias t k) :
    descend S x n p t = descend S (translate t x) n q 0 + bias t k := by
  induction n generalizing p q with
  | zero => simpa [descend] using he 0 (by simp)
  | succ n ih =>
    rw [descend,descend]
    exact ih (fun _ h => reset_shift he h)

theorem tint_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (he : p t = q 0 + bias t k) : tint p t = tint q 0 := by
  unfold tint
  rw [drift_zero,add_zero,he,show q 0 + bias t k + drift t = q 0 + ↑(5*k) by
    unfold bias
    push_cast
    ring, Int.floor_add_intCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [show (5 : Fin 5) = 0 by decide,zero_mul,add_zero]

/-- Inside one large plateau the two charts differ by a change of origin
and an integral multiple of five. This persists through all smaller scales. -/
theorem agree {t : Lattice d} (ht : δ t 0 ≤ 1)
    (hm : translate m x ∈ S.M n) (hnear : δ 0 m + 1 ≤ 2 * rad n)
    {N K : ℕ} (hN : n < N) (hK : n < K) :
    tint (chart S x N) t = approx S K (translate t x) := by
  obtain ⟨p,hp,ep⟩ := split_levels S x (show n+1 ≤ N from hN) (zero_slow N)
  obtain ⟨q,hq,eq⟩ := split_levels S (translate t x) (show n+1 ≤ K from hK) (zero_slow K)
  unfold approx chart
  rw [ep,eq,descend,descend]
  apply tint_shift (k := index p m - index q (m-t))
  apply descend_shift
  intro u hu
  have hdist : δ (u+t) m ≤ 3 * rad n := by
    have hd := δ_triangle (u+t) t m
    have hd' := δ_triangle t 0 m
    rw [show δ (u+t) t = δ u 0 by simpa using δ_add u 0 t] at hd
    omega
  have hdist' : δ u (m-t) ≤ 3 * rad n := by
    rw [← δ_add u (m-t) t,sub_add_cancel]
    exact hdist
  have hm' : translate (m-t) (translate t x) ∈ S.M n := by
    rw [tr_add,sub_add_cancel]
    exact hm
  rw [reset_core hp hm hdist, reset_core hq hm' hdist']
  unfold bias plateau
  have e : drift (m-t) + drift t = drift m := by rw [← drift_add,sub_add_cancel]
  rw [Int.cast_sub]
  linarith

/-- This property is orbit invariant because the witnessing origin may vary. -/
def Good (S : System d) (x : FreePart d) : Prop :=
  ∃ t : Lattice d, ∀ b : ℕ, ∃ n, b ≤ n ∧ translate t x ∈ near (rad n) (S.M n)

theorem good_shift (t : Lattice d) (hx : Good S x) : Good S (translate t x) := by
  obtain ⟨g,hg⟩ := hx
  exact ⟨g-t,by rw [tr_add,sub_add_cancel]; exact hg⟩

theorem good_marker (hx : Good S x) :
    ∃ n m, translate m x ∈ S.M n ∧ δ 0 m + 1 ≤ 2 * rad n := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨n,hn,hc⟩ := hg (δ 0 g)
  obtain ⟨v,hv,hm⟩ := near_iff.mp hc
  rw [tr_add] at hm
  refine ⟨n,v+g,hm,?_⟩
  have hh := δ_triangle 0 g (v+g)
  rw [show δ g (v+g) = δ v 0 by
    rw [δ_comm]; simpa using δ_add v 0 g] at hh
  have := rad_gt n
  omega

theorem stable (hx : Good S x) :
    ∃ a : Fin 5, ∃ b : ℕ, ∀ N, b ≤ N → approx S N x = a := by
  obtain ⟨n,m,hm,he⟩ := good_marker hx
  refine ⟨approx S (n+1) x,n+1,?_⟩
  intro N hN
  simpa [approx] using agree (t := 0) (by simp) hm he hN (Nat.lt_succ_self n)

end
end Phases
end OrientedLatticeShift

open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Phases
noncomputable section
variable {d : ℕ} {S : System d}

theorem hit_near {x : FreePart d} {n : ℕ} {g : Lattice d} :
    (∃ m, Hit S x n g m) ↔ translate g x ∈ near (4 * rad n) (S.M n) := by
  rw [near_iff]
  constructor
  · rintro ⟨m,h,h'⟩
    exact ⟨m-g,by rw [δ_sub,δ_comm]; exact h,by rw [tr_add,sub_add_cancel]; exact h'⟩
  · rintro ⟨v,h,h'⟩
    rw [tr_add] at h'
    refine ⟨v+g,?_,h'⟩
    rw [δ_comm,← δ_sub,add_sub_cancel_right]
    exact h

theorem reset_local (S : System d) (n : ℕ) {f : FreePart d → Lattice d → ℚ}
    (hf : ∀ g, IsLocallyConstant fun y => f y g) (g : Lattice d) :
    IsLocallyConstant fun y => reset S y n (f y) g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ef := (IsLocallyConstant.iff_eventually_eq _).mp (hf g) x
  by_cases h : ∃ m, Hit S x n g m
  · obtain ⟨m,hm⟩ := h
    have e : ∀ᶠ y in 𝓝 x, translate m y ∈ S.M n :=
      ((S.clop n).2.preimage (tr_cont m)).mem_nhds hm.2
    filter_upwards [ef,(IsLocallyConstant.iff_eventually_eq _).mp (hf m) x,e] with y eg em ey
    rw [reset_hit (show Hit S y n g m from ⟨hm.1,ey⟩),reset_hit hm]
    simp only [trim,plateau,index,eg,em]
  · have e : ∀ᶠ y in 𝓝 x, translate g y ∉ near (4 * rad n) (S.M n) :=
      ((clopen_near (S.clop n) _).1.isOpen_compl.preimage (tr_cont g)).mem_nhds
        (mt hit_near.mpr h)
    filter_upwards [ef,e] with y eg ey
    rw [reset_miss (mt hit_near.mp ey),reset_miss h]
    exact eg

theorem descend_local (S : System d) (n : ℕ) {f : FreePart d → Lattice d → ℚ}
    (hf : ∀ g, IsLocallyConstant fun y => f y g) (g : Lattice d) :
    IsLocallyConstant fun y => descend S y n (f y) g := by
  induction n generalizing f with
  | zero => exact hf g
  | succ n ih => exact ih (f := fun y => reset S y n (f y)) (reset_local S _ hf)

theorem approx_local (S : System d) (N : ℕ) : IsLocallyConstant (approx S N) := by
  have e := descend_local S N (f := fun _ _ => 0) (fun _ => (IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Eventually.of_forall fun _ => rfl)) 0
  rw [IsLocallyConstant.iff_eventually_eq] at e ⊢
  intro x
  filter_upwards [e x] with y hy
  simp only [approx,tint,chart,hy]

open Classical in
def color (S : System d) (x : FreePart d) : Fin 5 :=
  if h : Good S x then (stable h).choose else 0

theorem color_spec {x : FreePart d} (hx : Good S x) :
    ∃ b : ℕ, ∀ N, b ≤ N → approx S N x = color S x := by
  rw [color,dif_pos hx]
  exact (stable hx).choose_spec

theorem color_arc {x : FreePart d} (hx : Good S x) (i : Fin d) :
    P5 (color S x) (color S (translate (basis i) x)) := by
  obtain ⟨n,m,hm,h⟩ := good_marker hx
  obtain ⟨b,hb⟩ := color_spec hx
  obtain ⟨a,ha⟩ := color_spec (good_shift (basis i) hx)
  let N := n + b + a + 1
  have hn : n < N := by unfold N; omega
  have ht := agree (δ_basis i) hm h hn hn
  rw [← hb N (by unfold N; omega),← ha N (by unfold N; omega),← ht]
  exact tint_arc (descend_slow S x (zero_slow N)) i

local instance : MeasurableSpace (FreePart d) := borel _
local instance : MeasurableSpace (Fin 5) := borel _
local instance : BorelSpace (FreePart d) := ⟨rfl⟩

theorem good_meas (S : System d) : MeasurableSet {x | Good S x} := by
  simp only [Good, ofPred_exists, ofPred_forall]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.iInter
  intro b
  apply MeasurableSet.iUnion
  intro n
  by_cases h : b ≤ n
  · simp only [h,true_and]
    exact ((clopen_near (S.clop n) _).2.preimage (tr_cont t)).measurableSet
  · simp [h]

theorem color_iff (S : System d) (x : FreePart d) (a : Fin 5) :
    color S x = a ↔ (Good S x ∧ ∃ b : ℕ, ∀ N, b ≤ N → approx S N x = a) ∨
      (¬ Good S x ∧ 0 = a) := by
  by_cases h : Good S x
  · simp only [h,not_true_eq_false, false_and,or_false,true_and]
    obtain ⟨b,hb⟩ := color_spec h
    constructor
    · exact fun e => ⟨b,fun N hN => (hb N hN).trans e⟩
    · rintro ⟨c,hc⟩
      exact (hb (max b c) (le_max_left _ _)).symm.trans (hc (max b c) (le_max_right _ _))
  · simp [color,h]

theorem color_meas (S : System d) :
    @Measurable _ _ (borel _) (borel _) (color S) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {x | color S x = a}
  simp only [color_iff S _ a,ofPred_or,ofPred_and,ofPred_exists,ofPred_forall]
  apply MeasurableSet.union
  · apply (good_meas S).inter
    apply MeasurableSet.iUnion
    intro b
    apply MeasurableSet.iInter
    intro n
    exact MeasurableSet.iInter fun _ => ((approx_local S n).isClopen_fiber a).2.measurableSet
  · apply (good_meas S).compl.inter
    by_cases e : 0 = a <;> simp [e]

theorem systems (d : ℕ) :
    ∃ S : Ball d 10 → System d, ∀ x, ∃ i, Good (S i) x := by
  choose M ha hb using fun n => palette d (rad n) (rad_pos n)
  let S : Ball d 10 → System d := fun i =>
    ⟨fun n => M n i, fun n => (ha n i).1, fun n => (ha n i).2⟩
  refine ⟨S,?_⟩
  intro x
  choose i hi using fun n => hb n x
  obtain ⟨j,hj⟩ := Finite.exists_infinite_fiber i
  refine ⟨j,0,?_⟩
  intro b
  obtain ⟨n,he,hn⟩ := (Set.infinite_coe_iff.mp hj).exists_gt b
  change i n = j at he
  rw [tr_zero]
  exact ⟨n,hn.le,he ▸ hi n⟩

/-- Glue the pieces by giving the first applicable system priority on
the whole orbit. Only finitely many systems are needed. -/
theorem glue {I : Type} (F : I → System d) (s : Finset I) :
    ∃ c : FreePart d → Fin 5, Measurable c ∧
      ∀ x, (∃ i ∈ s, Good (F i) x) → ∀ j : Fin d, P5 (c x) (c (translate (basis j) x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨fun x => if Good (F i) x then color (F i) x else c x,
      Measurable.ite (good_meas (F i)) (color_meas _) hc,?_⟩
    intro x hx j
    by_cases hi : Good (F i) x
    · simp only [if_pos hi,if_pos (good_shift (basis j) hi)]
      exact color_arc hi j
    · have hno : ¬Good (F i) (translate (basis j) x) := by
        intro he
        have hh := good_shift (-(basis j)) he
        rw [tr_add,neg_add_cancel,tr_zero] at hh
        exact hi hh
      simp only [if_neg hi,if_neg hno]
      apply h
      obtain ⟨a,ha,hg⟩ := hx
      rcases Finset.mem_insert.mp ha with rfl|he
      · exact (hi hg).elim
      · exact ⟨a,he,hg⟩

theorem all_dimensions (d : ℕ) : BorelTo d P5 := by
  classical
  obtain ⟨F,hF⟩ := systems d
  let _ := Fintype.ofFinite (Ball d 10)
  obtain ⟨c,hc,h⟩ := glue F Finset.univ
  refine ⟨c,hc,?_⟩
  rintro x _ ⟨i,rfl⟩
  obtain ⟨a,ha⟩ := hF x
  exact h x ⟨a, Finset.mem_univ a,ha⟩ i

end
end Phases

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution (d : ℕ) (_hd : 1 < d) : BorelTo d P5 :=
  Phases.all_dimensions d
