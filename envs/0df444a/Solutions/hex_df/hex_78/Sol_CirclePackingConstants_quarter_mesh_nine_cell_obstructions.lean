-- Prove2me | solution 1 for CirclePackingConstants.quarter_mesh_nine_cell_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:47:20.70149+00:00
-- url     : https://prove2.me/submissions/a089be5d-b407-41ba-aa58-78e93118d443

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Data.Int.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace CirclePackingTileIntervals

/-- Integer intervals for a mesh projection. -/
structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

def Span.Holds (r : Span) (z : ℤ) : Prop := r.lo ≤ z ∧ z ≤ r.hi

def Span.diameterAcross (a b : Span) : ℤ := max (a.hi - b.lo) (b.hi - a.lo)

theorem Span.abs_sub_le {a b : Span} {x y : ℤ} (hx : a.Holds x) (hy : b.Holds y) :
    |x-y| ≤ a.diameterAcross b := by
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  apply abs_le.mpr
  constructor <;> unfold diameterAcross <;> omega

/-- A separated pair of centered labels admits an outer estimate on the rotated axes. -/
theorem diagonal_separation (dx dy d : ℤ)
    (h : d^2 < (|dx|+1)^2 + (|dy|+1)^2) :
    2*d^2 < (|dx+dy|+2)^2 + (|dx-dy|+2)^2 := by
  have hx : |2*dx| ≤ |dx+dy| + |dx-dy| := by
    convert abs_add_le (dx+dy) (dx-dy) using 1 <;> congr 1 <;> ring
  have hy : |2*dy| ≤ |dx+dy| + |dx-dy| := by
    simpa only [show 2*dy = (dx+dy)-(dx-dy) by ring] using
      (abs_sub (dx+dy) (dx-dy))
  have hsum : |dx| + |dy| ≤ |dx+dy| + |dx-dy| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)] at hx hy
    linarith
  nlinarith only [h, hsum, sq_abs dx, sq_abs dy, sq_abs (dx+dy), sq_abs (dx-dy)]

/-- A candidate lower bound for separation on one axis is certified by one squared inequality. -/
theorem projection_gap {u v e p D k : ℤ}
    (he : 0 ≤ e) (hp : |v| ≤ p) (h : D < (|u|+e)^2 + (|v|+e)^2)
    (hk : 0 < k) (hcheck : (k-1+e)^2 + (p+e)^2 ≤ D) : k ≤ |u| := by
  by_contra! hbad
  have hu : |u|+e ≤ k-1+e := by omega
  have hv : |v|+e ≤ p+e := by omega
  have hu2 : (|u|+e)^2 ≤ (k-1+e)^2 := by
    gcongr
  have hv2 : (|v|+e)^2 ≤ (p+e)^2 := by
    gcongr
  omega

/-- A failed orientation leaves a forced bound on both labels. -/
theorem oriented_gap {a b : Span} {x y k : ℤ} (hx : a.Holds x) (hy : b.Holds y)
    (hgap : k ≤ |x-y|) (hwrong : a.hi-b.lo < k) :
    x ≤ b.hi-k ∧ a.lo+k ≤ y := by
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  rcases le_total 0 (x-y) with h | h
  · rw [abs_of_nonneg h] at hgap
    omega
  · rw [abs_of_nonpos h] at hgap
    omega

end CirclePackingTileIntervals

set_option autoImplicit false

namespace CirclePackingTileOctagons
open CirclePackingTileIntervals

abbrev Point := ℤ × ℤ

inductive Axis | x | y | sum | diff deriving DecidableEq, Repr
inductive Direction | pos (axis : Axis) | neg (axis : Axis) deriving DecidableEq, Repr

def Axis.atPoint : Axis → Point → ℤ
  | .x, p => p.1
  | .y, p => p.2
  | .sum, p => p.1+p.2
  | .diff, p => p.1-p.2

def Axis.other : Axis → Axis
  | .x => .y
  | .y => .x
  | .sum => .diff
  | .diff => .sum

def Axis.slack : Axis → ℤ
  | .x | .y => 1
  | .sum | .diff => 2

def Direction.atPoint : Direction → Point → ℤ
  | .pos a, p => a.atPoint p
  | .neg a, p => -a.atPoint p

def Direction.coeff (u : Direction) : Point := (u.atPoint (1,0), u.atPoint (0,1))

theorem Direction.linear (u : Direction) (p : Point) :
    u.atPoint p = u.coeff.1 * p.1 + u.coeff.2 * p.2 := by
  rcases u with a | a <;> cases a <;> simp [coeff,atPoint,Axis.atPoint] <;> ring

structure Box where
  x : Span
  y : Span
  sum : Span
  diff : Span
  deriving DecidableEq, Inhabited, Repr

def Box.span (b : Box) : Axis → Span
  | .x => b.x
  | .y => b.y
  | .sum => b.sum
  | .diff => b.diff

def Box.upper (b : Box) : Direction → ℤ
  | .pos a => (b.span a).hi
  | .neg a => -(b.span a).lo

def Box.holds (b : Box) (p : Point) := ∀ u : Direction, u.atPoint p ≤ b.upper u

theorem Box.holds_span {b : Box} {p : Point} (h : b.holds p) (a : Axis) :
    (b.span a).Holds (a.atPoint p) := by
  have hl := h (.neg a)
  have hr := h (.pos a)
  simp only [Direction.atPoint,Box.upper] at hl hr
  exact ⟨by omega,hr⟩

def Box.change (b : Box) (a : Axis) (r : Span) : Box :=
  match a with
  | .x => {b with x:=r}
  | .y => {b with y:=r}
  | .sum => {b with sum:=r}
  | .diff => {b with diff:=r}

def Box.limit (b : Box) (v : Direction) (t : ℤ) : Box :=
  match v with
  | .pos a => b.change a {(b.span a) with hi:=min (b.span a).hi t}
  | .neg a => b.change a {(b.span a) with lo:=max (b.span a).lo (-t)}

theorem Box.limit_sound {b : Box} {p : Point} {v : Direction} {t : ℤ}
    (hb : b.holds p) (h : v.atPoint p ≤ t) : (b.limit v t).holds p := by
  intro u
  have hbase := hb u
  rcases u with a | a <;> rcases v with c | c <;> cases a <;> cases c <;>
    simp_all [limit,change,upper,span,Direction.atPoint] <;> omega

/-- All within-point projections used by the interval engine are obtained by
adding two signed linear bounds and outward division by one or two. -/
def linearEdit (b : Box) (target left right : Direction) (k t : ℤ) : Box :=
  if 0 < k ∧ k*target.coeff.1 = left.coeff.1+right.coeff.1 ∧
      k*target.coeff.2 = left.coeff.2+right.coeff.2 ∧
      b.upper left+b.upper right < k*(t+1) then b.limit target t else b

theorem linearEdit_sound {b : Box} {p : Point} (hb : b.holds p)
    (target left right : Direction) (k t : ℤ) : (linearEdit b target left right k t).holds p := by
  unfold linearEdit
  split
  next h =>
    obtain ⟨hk,hx,hy,hnum⟩ := h
    apply Box.limit_sound hb
    have he : k * target.atPoint p = left.atPoint p + right.atPoint p := by
      rw [Direction.linear target,Direction.linear left,Direction.linear right]
      linear_combination p.1*hx + p.2*hy
    by_contra! hn
    have hmul : k*(t+1) ≤ k*target.atPoint p :=
      mul_le_mul_of_nonneg_left (by omega) hk.le
    have hleft := hb left
    have hright := hb right
    omega
  next => exact hb

def separated (d : ℤ) (p q : Point) :=
  d^2 < (|p.1-q.1|+1)^2 + (|p.2-q.2|+1)^2

theorem separated_projection {d : ℤ} {p q : Point} (h : separated d p q) (a : Axis) :
    a.slack*d^2 < (|a.atPoint p-a.atPoint q|+a.slack)^2 +
      (|a.other.atPoint p-a.other.atPoint q|+a.slack)^2 := by
  have hd := diagonal_separation (p.1-q.1) (p.2-q.2) d h
  have s : p.1-q.1+(p.2-q.2) = p.1+p.2-(q.1+q.2) := by ring
  have t : p.1-q.1-(p.2-q.2) = p.1-p.2-(q.1-q.2) := by ring
  rw [s,t] at hd
  cases a <;> simp only [Axis.slack,Axis.atPoint,Axis.other,one_mul]
  · exact h
  · simpa only [separated,add_comm] using h
  · exact hd
  · simpa only [add_comm] using hd

/-- A directional cut moves the upper face of the first box and the lower
face of the second when strict separation rules out the opposite ordering. -/
def pairEdit (d : ℤ) (a : Axis) (b c : Box) (g : ℤ) : Box × Box :=
  let e := a.slack
  let p := (b.span a.other).diameterAcross (c.span a.other)
  if 0 < g ∧ (g-1+e)^2 + (p+e)^2 ≤ e*d^2 ∧ (b.span a).hi-(c.span a).lo < g then
    (b.limit (.pos a) ((c.span a).hi-g), c.limit (.neg a) (-((b.span a).lo+g)))
  else (b,c)

theorem pairEdit_sound {d : ℤ} {p q : Point} {b c : Box} (hb : b.holds p) (hc : c.holds q)
    (hs : separated d p q) (a : Axis) (g : ℤ) :
    (pairEdit d a b c g).1.holds p ∧ (pairEdit d a b c g).2.holds q := by
  unfold pairEdit
  dsimp only
  split
  next h =>
    obtain ⟨hg,hnum,hwrong⟩ := h
    have hother := Span.abs_sub_le (Box.holds_span hb a.other) (Box.holds_span hc a.other)
    have he : 0 ≤ a.slack := by cases a <;> decide
    have hd := projection_gap he hother (separated_projection hs a) hg hnum
    obtain ⟨hl,hr⟩ := oriented_gap (Box.holds_span hb a) (Box.holds_span hc a) hd hwrong
    exact ⟨Box.limit_sound hb hl,Box.limit_sound hc (by change -a.atPoint q ≤ -(_+_); omega)⟩
  next => exact ⟨hb,hc⟩

inductive Edit (n : ℕ) where
  | linear (i : Fin n) (target left right : Direction) (k bound : ℤ)
  | pair (i j : Fin n) (axis : Axis) (gap : ℤ)
  deriving Repr

def perform {n : ℕ} (d : ℤ) (s : Vector Box n) : Edit n → Vector Box n
  | .linear i t l r k b => s.set i.val (linearEdit s[i.val] t l r k b) i.isLt
  | .pair i j axis g =>
    if i=j then s else
    let (left,right) := pairEdit d axis s[i.val] s[j.val] g
    (s.set i.val left i.isLt).set j.val right j.isLt

def fits {n : ℕ} (s : Vector Box n) (p : Fin n → Point) :=
  ∀ i : Fin n, (s[i.val]).holds (p i)

def mutuallySeparated {n : ℕ} (d : ℤ) (p : Fin n → Point) :=
  ∀ i j, i ≠ j → separated d (p i) (p j)

theorem perform_sound {n : ℕ} {d : ℤ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (hd : mutuallySeparated d p) (e : Edit n) : fits (perform d s e) p := by
  cases e with
  | linear i t l r k b =>
    intro a
    by_cases he : i=a
    · subst a
      simpa [perform] using linearEdit_sound (hs i) t l r k b
    · have hval : i.val ≠ a.val := fun h => he (Fin.ext h)
      simpa [perform,Vector.getElem_set_ne _ _ hval] using hs a
  | pair i j axis gap =>
    by_cases he : i=j
    · simpa [perform,he] using hs
    · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
      have hpair := pairEdit_sound (hs i) (hs j) (hd _ _ he) axis gap
      intro a
      by_cases hi : i=a
      · subst a
        simpa [perform,he,Vector.getElem_set_ne _ _ hij.symm] using hpair.1
      · by_cases hj : j=a
        · subst a
          simpa [perform,he] using hpair.2
        · have hivi : i.val ≠ a.val := fun h => hi (Fin.ext h)
          have hivj : j.val ≠ a.val := fun h => hj (Fin.ext h)
          simpa [perform,he,Vector.getElem_set_ne _ _ hivi,Vector.getElem_set_ne _ _ hivj] using hs a

theorem edits_sound {n : ℕ} {d : ℤ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (hd : mutuallySeparated d p) (edits : List (Edit n)) :
    fits (edits.foldl (perform d) s) p := by
  induction edits generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (perform_sound hs hd e)

def lowerBranch {n : ℕ} (s : Vector Box n) (i : Fin n) (a : Axis) (cut : ℤ) :=
  s.set i.val ((s[i.val]).limit (.pos a) cut) i.isLt

def upperBranch {n : ℕ} (s : Vector Box n) (i : Fin n) (a : Axis) (cut : ℤ) :=
  s.set i.val ((s[i.val]).limit (.neg a) (-(cut+1))) i.isLt

theorem branch_choice {n : ℕ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (i : Fin n) (a : Axis) (cut : ℤ) :
    fits (lowerBranch s i a cut) p ∨ fits (upperBranch s i a cut) p := by
  by_cases h : a.atPoint (p i) ≤ cut
  · left
    intro j
    by_cases hj : i=j
    · subst j
      simpa [lowerBranch] using Box.limit_sound (hs i) (v:=.pos a) h
    · have hv : i.val ≠ j.val := fun e => hj (Fin.ext e)
      simpa [lowerBranch,Vector.getElem_set_ne _ _ hv] using hs j
  · right
    intro j
    by_cases hj : i=j
    · subst j
      have hneg : (Direction.neg a).atPoint (p i) ≤ -(cut+1) := by
        change -a.atPoint (p i) ≤ -(cut+1)
        omega
      simpa [upperBranch] using Box.limit_sound (hs i) hneg
    · have hv : i.val ≠ j.val := fun e => hj (Fin.ext e)
      simpa [upperBranch,Vector.getElem_set_ne _ _ hv] using hs j

inductive Trace (n : ℕ) where
  | close (steps : List (Edit n)) (i : Fin n) (a : Axis)
  | branch (steps : List (Edit n)) (i : Fin n) (a : Axis) (cut : ℤ) (left right : Trace n)

def Trace.check {n : ℕ} (d : ℤ) (s : Vector Box n) : Trace n → Bool
  | .close es i a =>
    let b := ((es.foldl (perform d) s)[i.val]).span a
    decide (b.hi < b.lo)
  | .branch es i a cut l r =>
    let t := es.foldl (perform d) s
    l.check d (lowerBranch t i a cut) && r.check d (upperBranch t i a cut)

theorem Trace.sound {n : ℕ} {d : ℤ} {s : Vector Box n} (t : Trace n) (hc : t.check d s = true) :
    ¬ ∃ p : Fin n → Point, fits s p ∧ mutuallySeparated d p := by
  induction t generalizing s with
  | close es i a =>
    rintro ⟨p,hs,hd⟩
    have h := Box.holds_span ((edits_sound hs hd es) i) a
    simp only [check,decide_eq_true_eq] at hc
    obtain ⟨hl,hh⟩ := h
    omega
  | branch es i a cut l r ihl ihr =>
    rintro ⟨p,hs,hd⟩
    simp only [check,Bool.and_eq_true] at hc
    rcases branch_choice (edits_sound hs hd es) i a cut with h | h
    · exact ihl hc.1 ⟨p,h,hd⟩
    · exact ihr hc.2 ⟨p,h,hd⟩

def initialBox (tile : ℤ) (x y : ℤ) : Box :=
  ⟨⟨x,x+tile⟩,⟨y,y+tile⟩,⟨x+y,x+y+2*tile⟩,⟨x-y-tile,x-y+tile⟩⟩

theorem initial_holds {tile x y : ℤ} {p : Point}
    (hx : x ≤ p.1 ∧ p.1 ≤ x+tile) (hy : y ≤ p.2 ∧ p.2 ≤ y+tile) :
    (initialBox tile x y).holds p := by
  intro dir
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  rcases dir with a | a <;> cases a <;>
    simp only [Direction.atPoint,Axis.atPoint,initialBox,Box.upper,Box.span] <;> omega

end CirclePackingTileOctagons

set_option autoImplicit false
namespace CirclePackingQuarterTransport
open CirclePackingTileOctagons

def inTile (t p : Point) : Prop :=
  960*t.1 ≤ p.1 ∧ p.1 ≤ 960*(t.1+1) ∧ 960*t.2 ≤ p.2 ∧ p.2 ≤ 960*(t.2+1)

def gridBox (t : Point) : Box :=
  ⟨⟨960*t.1,960*(t.1+1)⟩,⟨960*t.2,960*(t.2+1)⟩,
   ⟨960*(t.1+t.2),960*(t.1+t.2+2)⟩,⟨960*(t.1-t.2-1),960*(t.1-t.2+1)⟩⟩

theorem gridBox_holds {t p : Point} (h : inTile t p) : (gridBox t).holds p := by
  obtain ⟨hx,hX,hy,hY⟩ := h
  rintro (a|a) <;> cases a <;> simp [gridBox, Box.upper, Box.span,
    Direction.atPoint, Axis.atPoint] <;> omega

structure Motion where
  swap : Bool
  flipX : Bool
  flipY : Bool
  dx : ℤ
  dy : ℤ

def unswap (s : Bool) (x y : ℤ) : Point := if s then (y,x) else (x,y)
def undoTile (s : Bool) (u x : ℤ) := if s then u-x else x-u
def undoCoord (s : Bool) (u x : ℤ) := if s then 960*(u+1)-x else x-960*u
def Motion.tile (m : Motion) (t : Point) :=
  unswap m.swap (undoTile m.flipX m.dx t.1) (undoTile m.flipY m.dy t.2)
def Motion.point (m : Motion) (p : Point) :=
  unswap m.swap (undoCoord m.flipX m.dx p.1) (undoCoord m.flipY m.dy p.2)

theorem Motion.tile_sound (m : Motion) {t p : Point} (h : inTile t p) :
    inTile (m.tile t) (m.point p) := by
  obtain ⟨s,rx,ry,u,v⟩ := m
  obtain ⟨hx,hX,hy,hY⟩ := h
  cases s <;> cases rx <;> cases ry <;>
    simp [inTile,Motion.tile,Motion.point,unswap,undoTile,undoCoord] <;> omega

theorem undo_abs (s : Bool) (u x y : ℤ) :
    |undoCoord s u x - undoCoord s u y| = |x-y| := by
  cases s
  · simp [undoCoord]
  · simp only [undoCoord,if_true]
    rw [show 960*(u+1)-x-(960*(u+1)-y) = -(x-y) by ring, abs_neg]

theorem Motion.separation (m : Motion) {p q : Point} {d : ℤ} (h : separated d p q) :
    separated d (m.point p) (m.point q) := by
  obtain ⟨s,rx,ry,u,v⟩ := m
  cases s <;> simp only [separated,Motion.point,unswap,Bool.false_eq_true,
    if_false,if_true,undo_abs] at * <;> omega

def site (i : Fin 16) : Point := (i.val % 4,i.val / 4)

def Realizes (b : BitVec 16) : Prop :=
  ∃ q : Fin 16 → Point, (∀ i, b.getLsbD i.val = true → inTile (site i) (q i)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      separated 1536 (q i) (q j)

theorem forbids_transformed {b mask : BitVec 16} {n : ℕ} {initial : Vector Box n}
    (m : Motion) (indices : Vector (Fin 16) n)
    (distinct : Function.Injective indices.get)
    (marked : ∀ i : Fin n, mask.getLsbD (indices.get i).val = true)
    (boxes : ∀ i : Fin n, initial[i.val] = gridBox (m.tile (site (indices.get i))))
    (exclusion : ¬ ∃ p : Fin n → Point, fits initial p ∧ mutuallySeparated 1536 p)
    (real : Realizes b) : (b &&& mask) ≠ mask := by
  obtain ⟨q,hq,hd⟩ := real
  intro eq
  have hb (i : Fin n) : b.getLsbD (indices.get i).val = true := by
    have hh := congrArg (fun v : BitVec 16 => v.getLsbD (indices.get i).val) eq
    simpa [BitVec.getLsbD_and,marked i] using hh
  apply exclusion
  refine ⟨fun i => m.point (q (indices.get i)), ?_, ?_⟩
  · intro i
    rw [boxes i]
    exact gridBox_holds (m.tile_sound (hq _ (hb i)))
  · intro i j hij
    exact m.separation (hd _ _ (hb i) (hb j) (fun he => hij (distinct he)))

theorem popcount_sum {w : ℕ} (b : BitVec w) :
    b.cpop.toNat = ∑ i : Fin w, (b.getLsbD i.val).toNat := by
  have loop (n : ℕ) : b.cpopNatRec n 0 = ∑ i : Fin n, (b.getLsbD i.val).toNat := by
    induction n with
    | zero => simp [BitVec.cpopNatRec]
    | succ n ih =>
      rw [BitVec.cpopNatRec_succ, Fin.sum_univ_castSucc,
        BitVec.cpopNatRec_eq (acc := 0 + (b.getLsbD n).toNat), ih]
      simp
  rw [BitVec.toNat_cpop,loop]

end CirclePackingQuarterTransport

set_option autoImplicit false
namespace CirclePackingSignedBounds
open CirclePackingTileOctagons CirclePackingTileIntervals

def Upper (p : Point) (u : Direction) (b : ℤ) := u.atPoint p ≤ b

theorem combine {p : Point} {u v : Direction} {l r : ℤ} (t : Direction) (k z : ℤ)
    (left : Upper p u l) (right : Upper p v r)
    (valid : 0< k ∧ k*t.coeff.1=u.coeff.1+v.coeff.1 ∧
      k*t.coeff.2=u.coeff.2+v.coeff.2 ∧ l+r< k*(z+1)) : Upper p t z := by
  obtain ⟨positive,hx,hy,hbound⟩ := valid
  have he : k*t.atPoint p=u.atPoint p+v.atPoint p := by
    rw [Direction.linear t,Direction.linear u,Direction.linear v]
    linear_combination p.1*hx + p.2*hy
  unfold Upper at *
  by_contra! hn
  have hmul : k*(z+1)≤ k*t.atPoint p := mul_le_mul_of_nonneg_left (by omega) positive.le
  omega

theorem order {p q : Point} (a : Axis) (g : ℤ) {u v pl pu ql qu : ℤ}
    (hd : separated 1536 p q)
    (wrongP : Upper p (.pos a) u) (wrongQ : Upper q (.neg a) v)
    (pupp : Upper p (.pos a.other) pu) (plow : Upper p (.neg a.other) pl)
    (qupp : Upper q (.pos a.other) qu) (qlow : Upper q (.neg a.other) ql)
    (valid : 0< g ∧ u+v< g ∧ (g-1+a.slack)^2+(max (pu+ql) (qu+pl)+a.slack)^2 ≤ a.slack*1536^2) :
    g ≤ a.atPoint q-a.atPoint p := by
  obtain ⟨hg,hwrong,hsq⟩ := valid
  simp only [Upper,Direction.atPoint] at wrongP wrongQ pupp plow qupp qlow
  have habs : |a.other.atPoint p-a.other.atPoint q|≤ max (pu+ql) (qu+pl) := by
    apply abs_le.mpr
    omega
  have he : 0≤ a.slack := by cases a <;> decide
  have cut := projection_gap he habs (separated_projection hd a) hg hsq
  rcases le_total (a.atPoint p) (a.atPoint q) with h | h
  · rw [abs_of_nonpos (by omega)] at cut
    omega
  · rw [abs_of_nonneg (by omega)] at cut
    omega

theorem left_bound {p q : Point} {a : Axis} {g b : ℤ} (h : g≤ a.atPoint q-a.atPoint p)
    (hq : Upper q (.pos a) b) : Upper p (.pos a) (b-g) := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem right_bound {p q : Point} {a : Axis} {g b : ℤ} (h : g≤ a.atPoint q-a.atPoint p)
    (hp : Upper p (.neg a) b) : Upper q (.neg a) (b-g) := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem contradiction {p : Point} {a : Axis} {l u : ℤ}
    (hi : Upper p (.pos a) u) (lo : Upper p (.neg a) l) (bad : u+l<0) : False := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem alternatives (p : Point) (a : Axis) (t : ℤ) :
    Upper p (.pos a) t ∨ Upper p (.neg a) (-(t+1)) := by
  simp only [Upper,Direction.atPoint]
  omega

end CirclePackingSignedBounds

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingSignedBounds CirclePackingTileOctagons

inductive Fact (n : ℕ) where
  | bound (i : Fin n) (u : Direction) (z : ℤ)
  | gap (i j : Fin n) (a : Axis) (g : ℤ)
  | impossible
  deriving DecidableEq, Inhabited

def Fact.Holds {n : ℕ} (p : Fin n → Point) : Fact n → Prop
  | .bound i u z => Upper (p i) u z
  | .gap i j a g => g ≤ a.atPoint (p j)-a.atPoint (p i)
  | .impossible => False

inductive Rule (n : ℕ) where
  | base (i : Fin n) (u : Direction)
  | given (f : Fact n)
  | linear (i : Fin n) (t l r : Direction) (k z L R : ℤ)
  | sep (i j : Fin n) (a : Axis) (g u v pu pl qu ql : ℤ)
  | upper (i j : Fin n) (a : Axis) (g b : ℤ)
  | lower (i j : Fin n) (a : Axis) (g b : ℤ)
  | close (i : Fin n) (a : Axis) (u l : ℤ)

def Rule.conclusion {n : ℕ} (s : Vector Box n) : Rule n → Fact n
  | .base i u => .bound i u (s[i.val].upper u)
  | .given f => f
  | .linear i t _ _ _ z _ _ => .bound i t z
  | .sep i j a g .. => .gap i j a g
  | .upper i _ a g b => .bound i (.pos a) (b-g)
  | .lower _ j a g b => .bound j (.neg a) (b-g)
  | .close .. => .impossible

def Rule.premises {n : ℕ} : Rule n → List (Fact n)
  | .base .. | .given .. => []
  | .linear i _ l r _ _ L R => [.bound i l L,.bound i r R]
  | .sep i j a _ u v pu pl qu ql => [.bound i (.pos a) u,.bound j (.neg a) v,
      .bound i (.pos a.other) pu,.bound i (.neg a.other) pl,
      .bound j (.pos a.other) qu,.bound j (.neg a.other) ql]
  | .upper i j a g b => [.gap i j a g,.bound j (.pos a) b]
  | .lower i j a g b => [.gap i j a g,.bound i (.neg a) b]
  | .close i a u l => [.bound i (.pos a) u,.bound i (.neg a) l]

def Rule.valid {n : ℕ} (h : List (Fact n)) : Rule n → Bool
  | .base .. | .upper .. | .lower .. => true
  | .given f => decide (f ∈ h)
  | .linear _ t l r k z L R => decide (0< k ∧ k*t.coeff.1=l.coeff.1+r.coeff.1 ∧
      k*t.coeff.2=l.coeff.2+r.coeff.2 ∧ L+R< k*(z+1))
  | .sep i j a g u v pu pl qu ql => decide (i≠j ∧ 0< g ∧ u+v< g ∧
      (g-1+a.slack)^2+(max (pu+ql) (qu+pl)+a.slack)^2 ≤ a.slack*1536^2)
  | .close _ _ u l => decide (u+l<0)

theorem Rule.sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    (r : Rule n) (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (v : r.valid extra=true)
    (given : ∀ f ∈ r.premises, f.Holds p) : (r.conclusion s).Holds p := by
  cases r with
  | base i u => exact hs i u
  | given f => exact he _ (of_decide_eq_true v)
  | linear i t l r k z L R =>
    apply combine t k z (l:=L) (r:=R) (u:=l) (v:=r)
    · exact given (.bound i l L) (by simp [premises])
    · exact given (.bound i r R) (by simp [premises])
    · exact of_decide_eq_true v
  | sep i j a g u w pu pl qu ql =>
    obtain ⟨hne,hnum⟩ := of_decide_eq_true v
    apply order a g (hd i j hne) (u:=u) (v:=w) (pu:=pu) (pl:=pl) (qu:=qu) (ql:=ql)
    · exact given (.bound i (.pos a) u) (by simp [premises])
    · exact given (.bound j (.neg a) w) (by simp [premises])
    · exact given (.bound i (.pos a.other) pu) (by simp [premises])
    · exact given (.bound i (.neg a.other) pl) (by simp [premises])
    · exact given (.bound j (.pos a.other) qu) (by simp [premises])
    · exact given (.bound j (.neg a.other) ql) (by simp [premises])
    · exact hnum
  | upper i j a g b =>
    apply left_bound (p:=p i) (q:=p j) (a:=a) (b:=b) (g:=g)
    · exact given (.gap i j a g) (by simp [premises])
    · exact given (.bound j (.pos a) b) (by simp [premises])
  | lower i j a g b =>
    apply right_bound (p:=p i) (q:=p j) (a:=a) (b:=b) (g:=g)
    · exact given (.gap i j a g) (by simp [premises])
    · exact given (.bound i (.neg a) b) (by simp [premises])
  | close i a u l =>
    apply CirclePackingSignedBounds.contradiction (p:=p i) (a:=a) (l:=l) (u:=u)
    · exact given (.bound i (.pos a) u) (by simp [premises])
    · exact given (.bound i (.neg a) l) (by simp [premises])
    · exact of_decide_eq_true v

structure Entry (n : ℕ) where
  rule : Rule n
  refs : List ℕ

def references {n : ℕ} (s : Vector Box n) (ops : Array (Entry n)) (limit : ℕ) :
    List ℕ → List (Fact n) → Bool
  | [],[] => true
  | j::js,f::fs => match ops[j]? with
    | none => false
    | some pre => decide (j< limit) && decide (pre.rule.conclusion s=f) && references s ops limit js fs
  | _,_ => false

theorem references_sound {n : ℕ} {s : Vector Box n} {p : Fin n → Point}
    {ops : Array (Entry n)} {lim : ℕ} (prev : ∀ j < lim, ∀ e, ops[j]?=some e → (e.rule.conclusion s).Holds p)
    {js : List ℕ} {fs : List (Fact n)} (h : references s ops lim js fs = true) :
    ∀ f ∈ fs, f.Holds p := by
  induction js generalizing fs with
  | nil => cases fs <;> simp_all [references]
  | cons j js ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      cases hr : ops[j]? with
      | none => simp [references,hr] at h
      | some e =>
        simp only [references,hr,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with ⟨⟨hj,he⟩,ht⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          rw [←he]
          exact prev j hj e hr
        · exact ih ht _ tail

def accepted {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (ops : Array (Entry n)) (i : ℕ) :=
  match ops[i]? with
  | none => false
  | some e => e.rule.valid extra && references s ops i e.refs e.rule.premises

def verifies {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (ops : Array (Entry n)) (last : ℕ) :=
  (List.range ops.size).all (accepted s extra ops) &&
  match ops[last]? with
  | some e => decide (e.rule.conclusion s = .impossible)
  | none => false

theorem verifies_sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    {ops : Array (Entry n)} {last : ℕ} (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (h : verifies s extra ops last=true) : False := by
  unfold verifies at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨checks,finalCheck⟩ := h
  have sound (i : ℕ) : ∀ e, ops[i]?=some e → (e.rule.conclusion s).Holds p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro e hit
      have ib : i< ops.size := (Array.getElem?_eq_some_iff.mp hit).choose
      have entry := List.all_eq_true.mp checks i (List.mem_range.mpr ib)
      simp only [accepted,hit,Bool.and_eq_true] at entry
      exact e.rule.sound hs hd he entry.1 (references_sound ih entry.2)
  cases hit : ops[last]? with
  | none => simp [hit] at finalCheck
  | some e =>
    simp only [hit,decide_eq_true_eq] at finalCheck
    have valid := sound last e hit
    rw [finalCheck] at valid
    exact valid

end CirclePackingDeductionTable

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingTileOctagons

private def field (v pos bits : ℕ) := (v >>> pos) &&& ((1 <<< bits)-1)
private def ax (v : ℕ) : Axis := match v with | 0=>.x | 1=>.y | 2=>.sum | _=>.diff
private def dir (v : ℕ) : Direction :=
  if (v &&& 1)==0 then .pos (ax (v >>> 1)) else .neg (ax (v >>> 1))
private def signed (v : ℕ) : ℤ :=
  if (v &&& 1)==0 then (v >>> 1 : ℕ) else -((v >>> 1 : ℕ):ℤ)-1

/-- Decode data only. Every resulting arithmetic deduction and its dependencies are checked by `verifies`. -/
def decode {n : ℕ} (hn : 0< n) (v : ℕ) : Entry n :=
  let tag := field v 0 3
  let i : Fin n := ⟨(field v 3 6)%n,Nat.mod_lt _ hn⟩
  let j : Fin n := ⟨(field v 9 6)%n,Nat.mod_lt _ hn⟩
  let a := ax (field v 15 3)
  let t := dir (field v 15 3)
  let z (k : ℕ) := signed (field v (24+16*k) 16)
  let ref (skip k : ℕ) := field v (24+16*(skip+k)) 16
  match tag with
  | 0 => ⟨.base i t,[]⟩
  | 1 => ⟨.given (.bound i t (z 0)),[]⟩
  | 2 => ⟨.linear i t (dir (field v 18 3)) (dir (field v 21 3)) (z 0) (z 1) (z 2) (z 3),[ref 4 0,ref 4 1]⟩
  | 3 => ⟨.sep i j a (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6),[ref 7 0,ref 7 1,ref 7 2,ref 7 3,ref 7 4,ref 7 5]⟩
  | 4 => ⟨.upper i j a (z 0) (z 1),[ref 2 0,ref 2 1]⟩
  | 5 => ⟨.lower i j a (z 0) (z 1),[ref 2 0,ref 2 1]⟩
  | _ => ⟨.close i a (z 0) (z 1),[ref 2 0,ref 2 1]⟩

end CirclePackingDeductionTable

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingTileOctagons

/-- Small literal pages avoid evaluating the entire table when checking one reference. -/
inductive Pages where
  | page (codes : Array ℕ)
  | branch (even odd : Pages)

def Pages.word (p : Pages) (j pos : ℕ) : Option ℕ :=
  match p with
  | .page vals => if j=0 then vals[pos]? else none
  | .branch l r => if j%2=0 then l.word (j/2) pos else r.word (j/2) pos

def Pages.read {n : ℕ} (p : Pages) (hn : 0< n) (index : ℕ) : Option (Entry n) :=
  (p.word (index/16) (index%16)).map (decode hn)

abbrev Reader (n : ℕ) := ℕ → Option (Entry n)

def localRefs {n : ℕ} (s : Vector Box n) (read : Reader n) (limit : ℕ) :
    List ℕ → List (Fact n) → Bool
  | [],[] => true
  | j::js,f::fs => match read j with
    | none => false
    | some e => decide (j< limit) && decide (e.rule.conclusion s=f) && localRefs s read limit js fs
  | _,_ => false

theorem localRefs_sound {n : ℕ} {s : Vector Box n} {p : Fin n → Point} {read : Reader n}
    {lim : ℕ} (prev : ∀ j < lim, ∀ e, read j=some e → (e.rule.conclusion s).Holds p)
    {js : List ℕ} {fs : List (Fact n)} (h : localRefs s read lim js fs=true) :
    ∀ f ∈ fs, f.Holds p := by
  induction js generalizing fs with
  | nil => cases fs <;> simp_all [localRefs]
  | cons j js ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      cases hr : read j with
      | none => simp [localRefs,hr] at h
      | some e =>
        simp only [localRefs,hr,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with ⟨⟨hj,he⟩,ht⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          rw [←he]
          exact prev j hj e hr
        · exact ih ht _ tail

def atIndex {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (read : Reader n) (i : ℕ) :=
  match read i with
  | none => false
  | some e => e.rule.valid extra && localRefs s read i e.refs e.rule.premises

def Segment {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (read : Reader n) (lo hi : ℕ) :=
  ∀ i, lo≤ i → i< hi → atIndex s extra read i=true

theorem segment_of_test {n : ℕ} {s : Vector Box n} {extra : List (Fact n)} {read : Reader n}
    (lo count : ℕ) (h : (List.range count).all (fun k => atIndex s extra read (lo+k))=true) :
    Segment s extra read lo (lo+count) := by
  intro i low high
  have good := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rwa [show lo+(i-lo)=i by omega] at good

theorem append_segment {n : ℕ} {s : Vector Box n} {extra : List (Fact n)} {read : Reader n}
    {l m r : ℕ} (a : Segment s extra read l m) (b : Segment s extra read m r) :
    Segment s extra read l r := by
  intro i low high
  by_cases h : i< m
  · exact a i low h
  · exact b i (by omega) high

def closes {n : ℕ} (s : Vector Box n) (read : Reader n) (last : ℕ) : Bool :=
  match read last with
  | some e => decide (e.rule.conclusion s = Fact.impossible (n:=n))
  | none => false

theorem segments_sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    {read : Reader n} {last : ℕ} (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (checked : Segment s extra read 0 (last+1))
    (finalCheck : closes s read last=true) : False := by
  have sound (i : ℕ) : i≤ last → ∀ e, read i=some e → (e.rule.conclusion s).Holds p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro small e hit
      have entry := checked i (by omega) (by omega)
      simp only [atIndex,hit,Bool.and_eq_true] at entry
      exact e.rule.sound hs hd he entry.1 (localRefs_sound (fun j hj => ih j hj (by omega)) entry.2)
  cases hit : read last with
  | none => simp [closes,hit] at finalCheck
  | some e =>
    simp only [closes,hit,decide_eq_true_eq] at finalCheck
    have valid := sound last (by omega) e hit
    rw [finalCheck] at valid
    exact valid

end CirclePackingDeductionTable

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C0000000001050B0D
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 9 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x8,0x8010,0x10008,0x18008,0x10010,0x18010,0x5000400030002000100000000078000000780167f1680095c00040b,0x10,0x700061e00095c00040c,0x8008,0x900060eff095c00040d,0x10000,0x18018,0x0,0x8000,0x18]
private def page1 : Pages := .page #[0xd6003900c600f800f000ef0d920b370a5208bf19990af01042010c1b,0xb801001b2e1042010c1c,0x320100095b1042010c1d,0xfd00c3002a00b600fa002509970ba212b713ae0c370780067c000833,0xbc0103061b067c000835,0x300fc001400ca00f4000d0000020a000000f611dd07800bd2000203,0xc80105061b0bd2000205,0x50022000300fc00f600e2000005a40000020a1c73136a0a9600040b,0x106010711ed0a9600040d,0xdd00dc0032010100f900f8061b0876095b0aec05ed08bf104201801b,0x7201090780104201801c,0xc601090a52104201801d,0x104001a010600e200fd00fc0c970f0011ed136a0997020a09de00880b,0xc3010c0ba209de00880c,0x3010c000009de00880d,0xff001e010800070023002216eb1e001c831e00095b05a409ae008a13]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x18038,0x80007f002a0030007e00250eff168012b714a40eff07800a96000e33,0x760081047f0a96000e35,0x790038003c0056006f006e18971c241c1321700f9019a70e76018c43,0x3900830b370e76018c44,0x5a00831e000e76018c45,0x430078081d0ce802640004d0001a,0x4c00420032007800710043040f096c095b0ce80327081d0e7601801b,0x3d00870b480e7601801d,0x7b001a0eda0f001dda0002420022,0x7d0073008800720075004201e60780032d0780121b096c0e1c010803,0x4c008a040f0e1c010805,0x18007b0015003b00370086077f0eda095b0b480a9502640aaa00081b,0x10008c00000aaa00081d,0x8500790f8a189704870004f48032,0x850039003d0043007900780f8a0b370b48081d18970ce80f3e010c1b]
private def page4 : Pages := .branch page2 page3
private def page5 : Pages := .page #[0x180037077f0a9512150002668022,0x1700370f000a95046a0002478022,0x3f000d01ec0780096c0002420002,0x81d030019,0x43003b081d0b48032a0002c8001a,0x3b00440b48032a0e72000242001a,0x14003f0015003b000e0044000001ec095b0b480000032a041000001b,0x1000460000041000001d,0x2a00300015003b0026004412b714a4095b0b480000032a0410000c1b,0x10004800000410000c1d,0x2a00300031002f0049002c12b714a41c131e00040f07800410000c43,0x25004a07800410000c44,0x1400470000040f040f0002668002,0x3f004701ec040f02230002478002,0x2a004912b7040f16c70002668032,0x30004914a4040f10940002478032]
private def page6 : Pages := .page #[0x131013e0a9b0844008c25,0x301300014012d0128012700000106000000d6120507560bf4000203,0x12a014113160bf4000204,0xc80141061b0bf4000205,0x5013300030130012b012a0000049c000001061cef13160b1200040b,0x701441e000b1200040c,0x1430144120f0b1200040d,0x146000701430145000501301d211e00120f12ee00000106012400840b,0x301470000012400840d,0x14012d012e00be00c8011b000000d6097b0a52061b0114061c00001b,0x14201490722061c00001c,0x10014a00c80142012e012d00000106061b0722097b00d609a4008603,0xbe014b0a5209a4008604,0x14014b000009a4008605,0x13d001a01430145013101300e270f00120f12ee0a9b01060b0000880b,0x13f014e0b6a0b0000880c]
private def page7 : Pages := .branch page5 page6
private def page8 : Pages := .page #[0xb800bf1b2e0f9a010c1c,0x3200bf095b0f9a010c1d,0xbc002500a1001a002a00a4061b07800ab10f0012b70ec8080c008c23,0xb600c213ae080c008c24,0xb300a900c100b800b5003912431dc818f51b2e01c00b370e6c018833,0xb900c40ec20e6c018835,0xbe00100a5200000a52000247801a,0x14003f001500be004700bb000001ec095b0a52040f0164061c00001b,0x1000c70000061c00001d,0x1000bb00c8000d0015003f00000164061b0780095b01ec095c008603,0xbe00c90a52095c008604,0x4c0042003200c0009c0043040f096c095b0b94032f081d0f3201801b,0xc600cb0a520f3201801d,0xc3001a0ba20f001aa20002420022,0xa1001a00c8000d001800ca0ab10f00061b0780077f00f6080c008803,0x1400ce0000080c008805]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .branch page4 page9
private def page11 : Pages := .page #[0x1f001e000a0007001d0004167f1e00185b1e00077f0780095c008a13,0x10028,0x2100200f00095c008a14,0x500200000095c008a15,0x18030,0x30,0x8030,0x2600250010001b0024001200000780000005a40eff0f00095c008c1b,0x10030,0x2800271680095c008c1c,0x150027095b095c008c1d,0x18040,0x40,0x8040,0x2d002c00260025002b00280000078000000780167f1680095c009033,0x10040]
private def page12 : Pages := .page #[0x21011f0f000a08008a14,0x5011f00000a08008a15,0x1210021011e00c30113001a0a070f000a3b0ba2176d0f000b02000a23,0x11501220cff0b02000a25,0x11e00c3002a00b6011500250a3b0ba212b713ae0cff07800764000833,0xbc0124061b0764000835,0x3011d001400ca0117000d00000166000000f611f907800bea000203,0x119012613400bea000204,0xc80126061b0bea000205,0x501200003011d011a0119000004f8000001661cb913400aea00040b,0x701291e000aea00040c,0x128012912050aea00040d,0x10011b00c80127001500ca00000114061b0756095b00f6097c008603,0xbe012c0a52097c008604,0x14012c0000097c008605,0x125001a0128012a011e011d0d7f0f00120513160a3b01660a9c00880b]
private def page13 : Pages := .branch page11 page12
private def page14 : Pages := .page #[0x1800930015003b008d0086077f0eca095b0b480aa902640ab200081b,0x1000a000000ab200081d,0x9a00910f88189904890004f48032,0xa2002500a1001a002a0093048907800ab10f0012b70eca05dc008c23,0x3000a314a405dc008c24,0x9f009d009100380095003912371dca18991c2401d40b370dbe018833,0x9a00a50f880dbe018835,0x80007f002a0030009700250eff168012b714a40f1d07800a96000e33,0xa200a704890a96000e35,0xa4001a0ec80f001dc80002420022,0xa60073009c0072009f004201ca0780032f07801237096c0e2e010803,0x4c00aa040f0e2e010805,0xab00a90091003800a60039123d1dc818991c2401ca0b370dc4018833,0x9a00ac0f880dc4018835,0xad0073009c007200ab004201c40780032f0780123d096c0e32010803,0x4c00ae040f0e32010805]
private def page15 : Pages := .branch page13 page14
private def page16 : Pages := .page #[0x32005e095b0f12010c1d,0x400053006000380055003912151e00186d1c2402ee0b370da6018833,0x5b00610fe20da6018835,0x600038003c0056005b0059186d1c241c1321700fe219550e5c018c43,0x3900630b370e5c018c44,0x5a00631e000e5c018c45,0x4c00420032005f005d0043040f096c095b0d1202d5081d0e5c01801b,0x3d00660b480e5c01801d,0x650039003d00430060005f0fa40b370b48081d186d0d120f32010c1b,0x3800681c240f32010c1c,0x320068095b0f32010c1d,0x400053006a00380062003912151e00188d1c24023c0b370da6018833,0x65006b0fa40da6018835,0x6a0038003c005600650064188d1c241c1321700fa419930e70018c43,0x39006d0b370e70018c44,0x5a006d1e000e70018c45]
private def page17 : Pages := .page #[0x3014f0014014c014301420000006a000000ae120f07220bfa000203,0x145016012ee0bfa000204,0xc80160061b0bfa000205,0x14801520003014f01460145012304420000006a1d2112ee0b3600040b,0x701631e000b3600040c,0x162016312150b3600040d,0x3014f0150015e0162001a0000006a0aff0b2a12150f000460000223,0x164016612ca0460000224,0x15c01660ed30460000225,0x1680164133312ca00000e]
private def page18 : Pages := .branch page16 page17
private def page19 : Pages := .page #[0xc800df061b0aee000205,0x50022000300d3000a0008000005a4000004ee185b14a40a9600040b,0x700e11e000a9600040c,0xe000e111090a9600040d,0xdd00dc003200d800de0043061b0876095b0b200525081d103201801b,0x7200e40780103201801c,0xc600e40a52103201801d,0xcf00d5080b0bc513d10002668022,0xcf001a080b0f0006f40002630022,0xdb00e800e6007200e700dc015306f405df078013d108760fca010803,0xdd00e9061b0fca010805,0xd5001a00e000e200cf00d30bc50f001109136a080b04ee093e00880b,0xc300eb0ba2093e00880c,0x300eb0000093e00880d,0xd6003900c600e500d900d80d920b370a5208b119690b20103e010c1b,0xb800ee1b2e103e010c1c]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .branch page15 page20
private def page22 : Pages := .branch page10 page21
private def page23 : Pages := .page #[0x8018,0x10000f000e000d000c000b0000078000000780077f0780095c008603,0x10018,0x1200110f00095c008604,0x18000,0x1400110000095c008605,0x8020,0x10020,0x18020,0x180017001500120016000f077f0f00095b0f00077f0780095c00081b,0x20,0x1a00190f00095c00081c,0x1000190000095c00081d,0x18028,0x28,0x8028]
private def page24 : Pages := .page #[0x21010f0f0009ae008a14,0x5010f000009ae008a15,0x1110021010e00c300ff001a09ad0f0009dd0ba216eb0f000ad6000a23,0x10401120c970ad6000a25,0x10e00c3002a00b60104002509dd0ba212b713ae0c97078006e4000833,0xbc0114061b06e4000835,0x3010d001400ca0106000d000001c4000000f611ed07800bde000203,0xc80116061b0bde000205,0x501100003010d010800e200000552000001c41c83136a0ac000040b,0x701181e000ac000040c,0x117011811f90ac000040d,0x10a010108c10aec01140004d0001a,0x115001a01170119010e010d0cff0f0011f9134009dd01c40a3c00880b,0xc3011c0ba20a3c00880c,0x3011c00000a3c00880d,0x113001e011a000701110110176d1e001cb91e0009ad05520a08008a13]
private def page25 : Pages := .branch page23 page24
private def page26 : Pages := .page #[0x38008f1c240f3e010c1c,0x32008f095b0f3e010c1d,0x8e0025008d001a002a007b048707800aa90f0012b70eda05da008c23,0x30009214a405da008c24,0x8b008900910038007d0039122b1dda18991c2401e60b370db6018833,0x8500940f8a0db6018835,0x80007f002a0030008200250eff168012b714a40f1507800a96000e33,0x8e009604870a96000e35,0x910038003c00560085008418991c241c1321700f8a19ad0e78018c43,0x3900980b370e78018c44,0x5a00981e000e78018c45,0x4c00420032009000880043040f096c095b0ce6032d081d0e7801801b,0x3d009b0b480e7801801d,0x93001a0eca0f001dca0002420022,0x950073009c0072008b004201d40780032f0780122b096c0e28010803,0x4c009e040f0e28010805]
private def page27 : Pages := .branch page25 page26
private def page28 : Pages := .page #[0x4f0039003d0043004e004510940b370b48081d16c70e720eb0010c1b,0x3800501c240eb0010c1c,0x320050095b0eb0010c1d,0x20020,0x400053005200380041003912151e00180b1c24046a0b370da6018833,0x4f005410940da6018835,0x2f004b1e00037021700002420042,0x31004b1c13037018a30002630042,0x520038003c0056004f0057180b1c241c132170109418a30e1e018c43,0x3900580b370e1e018c44,0x38040,0x5a00581e000e1e018c45,0x4c004200320051004d0043040f096c095b0d740223081d0e1e01801b,0x3d005c0b480e1e01801d,0x5b0039003d0043005200510fe20b370b48081d180b0d740f12010c1b,0x38005e1c240f12010c1c]
private def page29 : Pages := .page #[0x3014e00000b0000880d,0x136001e014600070134013318a91e001d211e000a63049c0abe008a13,0x2101510f000abe008a14,0x148015101230abe008a15,0x14000b6014d00be0138014a12df13ae09a30a52064f0106068e000c1b,0x13c01540728068e000c1c,0x1001540000068e000c1d,0x156013c00100155014000be068d07280000009a12df0a5209a0008c1b,0xb6015713ae09a0008c1c,0x14d015709a309a0008c1d,0x150013f015900b6013d013c0aff0b6a134313ae0e2707280846000833,0x1a015a0f000846000834,0x156015a068d0846000835,0x156015b015c001a0159013f068d06ba0ed30f0013430b6a0884008c23,0xb6015d13ae0884008c24,0x150015d0aff0884008c25]
private def page30 : Pages := .branch page28 page29
private def page31 : Pages := .page #[0xc5007300cc007200b300420056078004df07801243096c0f08010803,0x4c00d0040f0f08010805,0xa1001a0009000800cf00020ab10f000eff14a4080b078006b400880b,0xc300d20ba206b400880c,0xcf00c3001500be00a100bb080b0ba2095b0a520ab101640bc600081b,0x1000d400000bc600081d,0xb600bc13ae061b0d920002478032,0xd6003900c6004300c100c00d920b370a52081d18f50b94100e010c1b,0xb800d71b2e100e010c1c,0x3200d7095b100e010c1d,0xd100cd00d900b800c5003913171aa219691b2e00560b370ee6018833,0xd600da0d920ee6018835,0xca000d00f6078008760002420002,0x1400c80000061b061b0002668002,0xca00c800f6061b05250002478002,0x300d3001400ca0009000d000004ee000000f60eff07800aee000203]
private def page32 : Pages := .branch page30 page31
private def page33 : Pages := .branch page27 page32
private def page34 : Pages := .page #[0x2f002e1e00095c009034,0x2a002e12b7095c009035,0x150010095b0000095b000266801a,0x10001b000e000d00150013000005a400000780095b05a4095c008603,0x2900330d24095c008604,0x18001700150029001c001b077f0f00095b0d24095b05a40a9600081b,0x1a00350f000a9600081c,0x10003500000a9600081d,0x30002514a407801c240002420032,0x2a002512b707800b370002630032,0x26002500100036002a0029000007800000046a12b70d24095c008c1b,0x30003a14a4095c008c1c,0x31002d1c1300001c130002668042,0x3b00100b4800000b48000247801a,0x100036000e000d001500340000046a00000780095b03c8095c008603,0x3b003e0b48095c008604]
private def page35 : Pages := .page #[0xc3012f0ba20a9c00880c,0x3012f00000a9c00880d,0x123001e012b00070121012018011e001cef1e000a0704f80a64008a13,0x2101320f000a64008a14,0x5013200000a64008a15,0x1340021013100c30123001a0a630f000a9b0ba218010f000b2a000a23,0x12501350d7f0b2a000a25,0x2a00b6012e00be00bc011b12b713ae097b0a52061b01140650000c1b,0x10013700000650000c1d,0x13800250010011b002a00be064f07800000011412b70a52095c008c1b,0x12e0139097b095c008c1d,0x13100c3013a00b6012500250a9b0ba212d713ae0d7f078007d8000833,0x1a013b0f0007d8000834,0x138013b064f07d8000835,0x138013c013d001a013a00c3064f07280e270f0012d70ba20844008c23,0xb6013e13ae0844008c24]
private def page36 : Pages := .branch page34 page35
private def page37 : Pages := .page #[0xaf00a90091003800ad003912411dc818991c2401c40b370dc6018833,0x9a00b00f880dc6018835,0xb10073009c007200af004201c20780032f07801241096c0e34010803,0x4c00b2040f0e34010805,0xb300a90091003800b1003912431dc818991c2401c20b370dc8018833,0x9a00b40f880dc8018835,0x13ae010031,0x9100b6189913ae04eb0002a88032,0xb6002513ae07801b2e0002420032,0xb600b713ae04eb0ec20002478032,0x2a00b60015003b00b7008612b713ae095b0b4804eb0264061c000c1b,0x2500ba0780061c000c1c,0x1000ba0000061c000c1d,0xbc0025001000bb002a003b061b07800000016412b70b48095c008c1b,0xb600bd13ae095c008c1c,0xb90039003d0043009100900ec20b370b48081d18990ce60f9a010c1b]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .page #[0x4c00420032006900670043040f096c095b0cf20313081d0e7001801b,0x3d00700b480e7001801d,0x30000,0x30020,0x6c0073007100720040004201fe0780032707801215096c0e0c010803,0x4c0074040f0e0c010805,0x6f006a0f90188d047f0004f48032,0x6f0039003d0043006a00690f900b370b48081d188d0cf20f3c010c1b,0x3800771c240f3c010c1c,0x320077095b0f3c010c1d,0x7600250037001a002a0017047f07800a950f0012b70f0005ca008c23,0x30007a14a405ca008c24,0x75005300790038006c0039121b1e0018971c2401fe0b370daa018833,0x6f007c0f900daa018835,0x8038,0x10038]
private def page40 : Pages := .page #[0x3200ee095b103e010c1d,0xea00cd00f000b800db003915e51aa219991b2e01530b37101c018833,0xd600f10d92101c018835,0x300ec001400ca00e0000d00000264000000f6110907800bc2000203,0xc800f3061b0bc2000205,0x50022000300ec00e300e2000005a4000002641b9f136a0a9600040b,0xf400f511dd0a9600040d,0xdd00dc003200ef00e600e5061b0876095b0af005df08b1104001801b,0x7200f70780104001801c,0xc600f70a52104001801d,0xf200ea028915e50c370004f48022,0xfa001a00f400e200ed00ec0c370f0011dd136a093d0264099800880b,0xc300fb0ba2099800880c,0x300fb0000099800880d,0x23002100fd00c3001f001a095b0f0009970ba2167f0f000ab4000a23,0xfa00fe0c370ab4000a25]
private def page41 : Pages := .branch page39 page40
private def page42 : Pages := .branch page38 page41
private def page43 : Pages := .branch page33 page42
private def page44 : Pages := .branch page22 page43
private def data1 : Reader 9 := page44.read (by decide)
private def assumptions1 : List (Fact 9) := [(.bound 3 (.pos .diff) (-1039)),(.bound 6 (.pos .y) 2519)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part1_240 : Segment initial assumptions1 data1 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part1_288 : Segment initial assumptions1 data1 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part1_336 : Segment initial assumptions1 data1 336 362 := segment_of_test 336 26 (by decide +kernel)
private theorem leaf1 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 3) (.pos .diff) (-1039)) (hl2 : Upper (p 6) (.pos .y) 2519) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=361) hs hd ?_ (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 part1_144)) (append_segment (append_segment part1_192 part1_240) (append_segment part1_288 part1_336))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page45 : Pages := .page #[0x3e103ef08950bf601b00004d0001a,0x4c038c039003ef03e203e1040f078c0a230bf603b508950f0001801b,0x38d040106680f0001801c,0x3d04010b480f0001801d,0x3f503ea03170b490e610002ec8022,0x3f5001a03170f000be80002e10022,0x405001a0be80f001ae80002420022,0x3ea04040b490e6119ab0002668022,0x3ea001a0b490f0003b60002630022,0x404001a0370011303ea03e90e610f000fff12580b4900ac0b5200880b,0x40504090be80b5200880c,0x3040900000b5200880d,0x38f03ff0407040603ec04080fff130419ab1ae80ff703b60cfa018223,0x3f5040c03170cfa018225,0x3fe03f00da01a5106590004f48032,0x3fb03f214a2077e1c200002420032]
private def page46 : Pages := .branch page0 page45
private def page47 : Pages := .page #[0xb701ff0c2f1014018c44,0x5a01ff1e001014018c45,0x1ed01e80144069a07de0002420002,0x1401e80000069a069a0002630002,0x1f60113025e125814b6000242000a,0x301e900000fcd0fcd000266800a,0x301f6001401ed01e901e80000025e000001440fcd069a0bc2000203,0x113020612580bc2000204,0x470206040f0bc2000205,0x1f001fb08490c2601ee0004d0001a,0x1ee00100a0300000a03000266801a,0x1002090047020701ee01ed000001ee040f06960a0301440a06008603,0x3b020b0b480a06008604,0x14020b00000a06008605,0x4c0202020a01fb01f101f0040f07de0a030c26039d08490ee601801b,0x203020e069a0ee601801c]
private def page48 : Pages := .branch page46 page47
private def page49 : Pages := .page #[0xf4001a090d0f0005f20002630022,0xf800f700ff00d000fa01000f6f16f2149b1b960be705f20bd2018223,0xf60101010d0bd2018225,0xff00d000bd003800f600b7149b1b9619cd1c24010d0c2f0f30018833,0xcc01030dfe0f30018835,0x300fc00000f850f85000266800a,0x10500f700ff00d0010201000f8516f2149b1b960cdf05f20be8018223,0x104010601310be8018225,0x2d2010011,0x50108000300f300fe00ee000002d2000003881a1b136a0b7600040b,0x701091e000b7600040c,0xfc01090f850b7600040d,0xe8001a00fc010a00f400f30b8d0f000f85128a090d038809c000880b,0xc2010c0c9609c000880c,0x3010c000009c000880d,0x3010d0014003f00fc000d000002d6000001ec0f8507800ba8000203]
private def page50 : Pages := .page #[0x4de04fd143e06ec1b2a0002420032,0x4ff04de04b904ce04fe04cc13eb143e0a270aae068700c8067c000c1b,0x4fd050106ec067c000c1c,0x4fe04fd0010050204ff04ce068706ec0000007013eb0aae09cc008c1b,0x4de0503143e09cc008c1c,0x4b905030a2709cc008c1d,0x4e304d704eb04f104d104d00d760d510aae09711a850b10107a010c1b,0x50005061b2a107a010c1c,0x4e905060a27107a010c1d,0x4f604f50508050004d804d71a4b1a981aa11b2a03670d5110f0018833,0x4f70509038e10f0018834,0x4e305090d7610f0018835,0x4e2002f1ddb1e0000240002c80042,0x4e2002d1ddb00001ddb0002c58042,0x2f050c1e0000241e240002420042,0x50d002d1ddb00001ddb0002668042]
private def page51 : Pages := .branch page49 page50
private def page52 : Pages := .page #[0x302ed001402e202df02de0000018c0000012e0fef06780be6000203,0x113030012580be6000204,0x470300040f0be6000205,0x2e300100a1900000a19000266801a,0x1002f20047030102e302e2000001c8040f06720a19012e0a1c008603,0x3b03040b480a1c008604,0x14030400000a1c008605,0x4c02fc030302f402e602e5040f07a60a190c1603a5086f0ef001801b,0x2fd030706780ef001801c,0x3d03070b480ef001801d,0x2f802ee029b0ae90d850002ec8022,0x2f8001a029b0f000c640002e10022,0x30b001a0c640f001b640002420022,0x2ee030a0ae90d85186f0002668022,0x2ee001a0ae90f0004160002630022,0x30a001a0302011302ee02ed0d850f000ff512580ae9018c0afc00880b]
private def page53 : Pages := .branch page51 page52
private def page54 : Pages := .branch page48 page53
private def page55 : Pages := .page #[0x37404690a23016608bd000263001a,0x46b00100b1400000b14000247801a,0x1404570374046b04550469000001100a230b1404450166049600001b,0x1004820000049600001d,0x100469048304520374045700000166049506660a2301100a24008603,0x46b04840b140a24008604,0x47e047d0390046d045a0480044507760a230bac03e108bd0f4001801b,0x47f048606660f4001801c,0x48104860b140f4001801d,0x473046403430b610ea50002ec8022,0x473001a03430f000bbc0002e10022,0x48a001a0bbc0f001abc0002420022,0x46404890b610ea51a070002668022,0x464001a0b610f00039e0002630022,0x304630464048a0461001a000000680b610bbc10c10f000278000223,0x489048e0ea50278000225]
private def page56 : Pages := .branch page3 page55
private def page57 : Pages := .page #[0x1002720047027d02660265000001de040f06860a0d013a0a10008603,0x3b02800b480a10008604,0x14028000000a10008605,0x4c0278027f027402490268040f07c40a0d0c20039f08590eea01801b,0x2790283068a0eea01801c,0x3d02830b480eea01801d,0x277026e02470a8b0cd30002ec8022,0x26e02860a8b0cd3175f0002668022,0x26e001a0a8b0f0004740002630022,0x286001a027e0113026e026d0cd30f000fe112580a8b020a0aa600880b,0xc202890c960aa600880c,0x3028900000aa600880d,0x27b027a028700d0027002880fdd1462175f1b960e6b04740c40018223,0x277028c02470c40018225,0xb600300282003b00ba027213af14a40a0f0b48061d01de05a6000c1b,0x25028e078005a6000c1c]
private def page58 : Pages := .branch page56 page57
private def page59 : Pages := .page #[0x17700d0017f0038016b00b715b71b9619f51c2401bb0c2f0fb0018833,0x16e01800df00fb0018835,0x17901130296125814ee000242000a,0x4c016f0172017e01750174040f07ec09fd0c2c0399083f0ee401801b,0x170018306a20ee401801c,0x3d01830b480ee401801d,0x181017a01bf09ff0bbf0002ec8022,0x17a018609ff0bbf15bf0002668022,0x17a001a09ff0f0005000002630022,0x186001a015b0113017a01790bbf0f000fc5125809ff02960a0400880b,0xc201890c960a0400880c,0x3018900000a0400880d,0x1710182018700d0017c01880fc514ee15bf1b960de305000c28018223,0x181018c01bf0c28018225,0x16e00b7003d0184017f017e0df00c2f0b48084119f50c2c0ffa010c1b,0x38018e1c240ffa010c1c]
private def page60 : Pages := .page #[0x364037f02c30cb0018225,0x3690363003d0376036103600dd20ca90b4808891a370c0c101c010c1b,0x3803811c24101c010c1c,0x37103810a21101c010c1d,0x37a0379038300380364036318ef1b3c1a3d1c2402c30ca910a6018833,0x37b038403ea10a6018834,0x36903840dd210a6018835,0x368002f1cd71e0001280002c80042,0x2f03871e0001281f280002420042,0x383003800c80388036903681a3d1c241d0b1f280dd21cd7103a018c43,0x38503890cbb103a018c44,0x5a03891e00103a018c45,0x373036f01240668078c0002420002,0x14036f0000066806680002630002,0x37d0113011e12581376000242000a,0x3037000000fff0fff000266800a]
private def page61 : Pages := .branch page59 page60
private def page62 : Pages := .branch page58 page61
private def page63 : Pages := .branch page54 page62
private def page64 : Pages := .page #[0x390043e0a231034010c1d,0x436042e0438041f042d04160b590bd813b3149a0e79077207a2000833,0x1a04410f0007a2000834,0x430042f044004390419041819cb1ad81a571c0c03270d1110ce018833,0x431044303ae10ce018834,0x42204430d9810ce018835,0x421002f1d791e0000860002c80042,0x421002d1d7900001d790002c58042,0x2f04461e0000861e860002420042,0x447002d1d7900001d790002668042,0x2d0446043704420447041f00000086065d075e1d79149a0976009033,0x2f044a1e000976009034,0x440043904490448042204211a571c0c1d791e860d981d79106e018c43,0x444044c0d1f106e018c44,0x5a044c1e00106e018c45,0x429036f0120066807880002420002]
private def page65 : Pages := .branch page5 page64
private def page66 : Pages := .page #[0x3022e001402260222022100000238000001400fd506920bca000203,0x113024012580bca000204,0x470240040f0bca000205,0x22700100a0700000a07000266801a,0x1002330047024102270226000001ea040f068e0a0701400a0a008603,0x3b02440b480a0a008604,0x14024400000a0a008605,0x4c023c0243023501f10229040f07d20a070c24039d084f0ee801801b,0x23d024706920ee801801c,0x3d02470b480ee801801d,0x238022f02190a5d0c770002ec8022,0x22f024a0a5d0c7716d50002668022,0x22f001a0a5d0f0004a20002630022,0x24a001a02420113022f022e0c770f000fd912580a5d02380a7400880b,0xc2024d0c960a7400880c,0x3024d00000a7400880d]
private def page67 : Pages := .branch page65 page66
private def page68 : Pages := .page #[0x3b013f0b4809fc008604,0x14013f000009fc008605,0x4c0137013e00d800e00043040f07f609f90c3c0391081d0eda01801b,0x138014206a80eda01801c,0x12e013209f70bb515ad0002668022,0x12e001a09f70f0005080002630022,0x132001a013d0113012e012d0bb50f000fc3125809f7029e09fe00880b,0xc201460c9609fe00880c,0x30146000009fe00880d,0x13a0139014400d0013001450fbf14f615ad1b960d9f05080c22018223,0x136014901a10c22018225,0xb600300141003b00ba013413af14a409fb0b48061d02040580000c1b,0x25014b07800580000c1c,0xcc00b7003d014300bd00d80dfe0c2f0b48083119cd0c3c0fee010c1b,0x38014d1c240fee010c1c,0x13e014d09f90fee010c1d]
private def page69 : Pages := .page #[0x31f033e0dde1098018835,0x33d003800c800c7031f031e1a311c241d0b1f620dde1c971024018c43,0x33f03410c931024018c44,0x5a03411e001024018c45,0x32903250128066e07960002420002,0x1403250000066e066e0002630002,0x3340113014a125813a2000242000a,0x3032600000ff90ff9000266800a,0x3033400140329032603250000014a000001280ff9066e0bee000203,0x113034812580bee000204,0x470348040f0bee000205,0x32a00100a1f00000a1f000266801a,0x10033a00470349032a0329000001bc040f066a0a1f01280a22008603,0x3b034c0b480a22008604,0x14034c00000a22008605,0x4c0344034b033c032d032c040f07960a1f0c0e03a9087f0ef401801b]
private def page70 : Pages := .branch page68 page69
private def page71 : Pages := .branch page67 page70
private def page72 : Pages := .page #[0x3800bf1c240fb2010c1c,0xba002500a1001a00b600a4061d07800ab10f0013af0ec8080e008c23,0x3000c114a4080e008c24,0xb300a900bd003800b500b712431dc819cd1c2401c00c2f0dc8018833,0xbe00c30e860dc8018835,0x80007f00b6003000a800250eff168013af14a40f1f07800a96000e33,0xba00c5061d0a96000e35,0x2f00b91e0001621f620002420042,0xbc002d1d0b00001d0b0002668042,0xbc00b91d0b01621ba90002630042,0xbd003800c800c700be00c919cd1c241d0b1f620e861ba91002018c43,0xb700ca0c2f1002018c44,0x5a00ca1e001002018c45,0x4300c0081d0c72022a0004d0001a,0x4c0042003200c0009c0043040f096c095b0c72032f081d0ebc01801b,0x3d00ce0b480ebc01801d]
private def page73 : Pages := .page #[0x49204bd0b690ebf1a290002668022,0x492001a0b690f0003960002630022,0x30491049204be048f001a000000520b690baa111d0f0002c8000223,0x4bd04c20ebf02c8000225,0x4bd001a04c30113049204910ebf0f00118712580b6900520b7200880b,0x4be04c40baa0b7200880c,0x304c400000b7200880d,0x4a204a90d41145a07180002c80032,0x4ae049c0d801a6f06770004f48032,0x4a2049c0d411a6f13d90004d58032,0x4a904c7145a07181b720002420032,0x4c904a904b9049904c8049713d9145a0a270ae8067701240650000c1b,0x4c704cb07180650000c1c,0x4c804c7001004cc04c9049906770718000000c813d90ae809ac008c1b,0x4a904cd145a09ac008c1c,0x4ae04a204b404bb049c049b0d800d410ae8091d1a6f0b6a1062010c1b]
private def page74 : Pages := .branch page72 page73
private def page75 : Pages := .page #[0x3b02bf0b480a16008604,0x1402bf00000a16008605,0x4c02b702be02b0028502a4040f07b80a110c1c03a108630eec01801b,0x2b802c206820eec01801c,0x3d02c20b480eec01801d,0x2b302aa02730abd0d310002ec8022,0x2b3001a02730f000c8c0002e10022,0x2c6001a0c8c0f001b8c0002420022,0x2aa02c50abd0d3117ef0002668022,0x2aa001a0abd0f0004420002630022,0x2c5001a02bd011302aa02a90d310f000fe912580abd01d80ad400880b,0x2c602ca0c8c0ad400880c,0x302ca00000ad400880d,0x2ba02b902c802c702ac02c90fe5143017ef1b8c0ea104420c50018223,0x2b302cd02730c50018225,0xb6003002c1003b00ba02ae13af14a40a150b48061d01d605b0000c1b]
private def page76 : Pages := .branch page74 page75
private def page77 : Pages := .page #[0x1ba01b401d10a110be30002ec8022,0x1b401c00a110be315f50002668022,0x1b4001a0a110f0004ee0002630022,0x1c0001a01be011301b401b30be30f000fc912580a1102840a1c00880b,0xc201c30c960a1c00880c,0x301c300000a1c00880d,0x1ab01bb01c100d001b601c20fc714dc15f51b960df304ee0c2a018223,0x1ba01c601d10c2a018225,0x1c100d001b8003801ba00b715f51b9619f91c2401d10c2f0fca018833,0x19501c80dee0fca018835,0x19c01bd0148069e07e60002420002,0x1401bd0000069e069e0002630002,0x1c40113027a125814d2000242000a,0x301be00000fc90fc9000266800a,0x301c40014019c01be01bd0000027a000001480fc9069e0bbc000203,0x11301ce12580bbc000204]
private def page78 : Pages := .page #[0x3be002d1d0f00001d0f0002668042,0x3b9003803c003bf03a803a71a491c241d0f1ef00dba1d0f104e018c43,0x3bb03c10cdb104e018c44,0x5a03c11e00104e018c45,0x3b3011300e61258133e000242000a,0x4c038c039003b803ac03ab040f078c0a230bfe03b108910efc01801b,0x38d03c506680efc01801c,0x3d03c50b480efc01801d,0x3bc03b402f90b330e2d0002ec8022,0x3bc001a02f90f000c060002e10022,0x3c9001a0c060f001b060002420022,0x3b403c80b330e2d19610002668022,0x3b4001a0b330f0003cc0002630022,0x3c8001a0370011303b403b30e2d0f000fff12580b3300e60b4000880b,0x3c903cd0c060b4000880c,0x303cd00000b4000880d]
private def page79 : Pages := .branch page77 page78
private def page80 : Pages := .branch page76 page79
private def page81 : Pages := .branch page71 page80
private def page82 : Pages := .branch page63 page81
private def page83 : Pages := .page #[0x414040f041d041c03fe03fd1a531c201d611e9e0da01d611068018c43,0x41804200d111068018c44,0x5a04201e001068018c45,0x40d00031011000010110002ec800a,0x402041308970bf001ac0004d0001a,0x41100100b4400000b44000247801a,0x1403730374041100470424000001240a230b44040f01ac041c00001b,0x1004260000041c00001d,0x1004240427036f03740373000001ac041b06680a2301240a24008603,0x41104280b440a24008604,0x4c038c0390041304030402040f078c0a230bf003b708970f0401801b,0x38d042a06680f0401801c,0x425042a0b440f0401801d,0x419040b03270b510e790002ec8022,0x419001a03270f000bd80002e10022,0x42e001a0bd80f001ad80002420022]
private def page84 : Pages := .branch page11 page83
private def page85 : Pages := .page #[0x302140014020c020802070000024e000001420fd106960bc6000203,0x113022012580bc6000204,0x470220040f0bc6000205,0x20f01fb084b0c2601ec0004d0001a,0x20d00100a0500000a05000266801a,0x10022300470221020d020c000001ec040f06920a0501420a08008603,0x3b02250b480a08008604,0x14022500000a08008605,0x4c021c022401fb01f1020f040f07d80a050c26039d084b0ee601801b,0x21d022806960ee601801c,0x21b021502070a470c4f0002ec8022,0x215022a0a470c4f16970002668022,0x215001a0a470f0004b80002630022,0x22a001a02220113021502140c4f0f000fd512580a47024e0a5e00880b,0xc2022d0c960a5e00880c,0x3022d00000a5e00880d]
private def page86 : Pages := .branch page84 page85
private def page87 : Pages := .page #[0xcc011f0dfe0f84018835,0x11b011302b41258150c000242000a,0x3011100000fb70fb7000266800a,0x30113000012581258000263000a,0x3011b0014011601110110000002b4000001760fb706e20bb0000203,0x113012412580bb0000204,0x470124040f0bb0000205,0x1000de00470125011701160000020e040f06a809d1017609fa008603,0x3b01270b4809fa008604,0x140127000009fa008605,0x11c011e09e10bab158d0002668022,0x11c001a09e10f00051e0002630022,0x11e001a01260113011c011b0bab0f000fbf125809e102b409f800880b,0xc2012c0c9609f800880c,0x3012c000009f800880d,0x1220121012a00d00107012b0fb7150c158d1b960d19051e0c1a018223]
private def page88 : Pages := .page #[0x50a05080d611aa114010004d58032,0x51c05040520051f0010051d0a290a7214011418000006b206b8000633,0x5020521007006b8000634,0x51e0521069b06b8000635,0x52305020d53007000001e]
private def page89 : Pages := .branch page87 page88
private def page90 : Pages := .page #[0x3050301012c0672079e0002420002,0x1403010000067206720002630002,0x31001130168125813c0000242000a,0x3030200000ff50ff5000266800a,0x303100014030503020301000001680000012c0ff506720bea000203,0x113032412580bea000204,0x470324040f0bea000205,0x30600100a1b00000a1b000266801a,0x1003160047032503060305000001c4040f066e0a1b012c0a20008603,0x3b03280b480a20008604,0x14032800000a20008605,0x4c03200327031803090308040f079e0a1b0c1203a708770ef201801b,0x321032b06720ef201801c,0x3d032b0b480ef201801d,0x31c031102ab0afb0da70002ec8022,0x31c001a02ab0f000c540002e10022]
private def page91 : Pages := .branch page89 page90
private def page92 : Pages := .branch page86 page91
private def page93 : Pages := .page #[0x492049f0b690862008c25,0x48c048b049c0495047304721a071abc1a6f1bb603430d2f10e0018833,0x48d04a1039e10e0018834,0x47c04a10d8a10e0018835,0x47b002f1da51e00005a0002c80042,0x47b002d1da500001da50002c58042,0x2f04a41e00005a1e5a0002420042,0x4a5002d1da500001da50002668042,0x2d04a40493049e04a504790000005a066b071e1da5147409a6009033,0x2f04a81e0009a6009034,0x5a047b047c04a204a704951e001da50d8a0d411da51bb602aa011033,0x4a604aa1e5a02aa011034,0x49c04ab04a704a6047c047b1a6f1bb01da51e5a0d8a1da51080018c43,0x4a204ac0d411080018c44,0x5a04ac1e001080018c45,0x485045200f0066607560002420002]
private def page94 : Pages := .branch page14 page93
private def page95 : Pages := .page #[0x10028f0047029d02820281000001da040f06820a0f01380a12008603,0x3b02a00b480a12008604,0x1402a000000a12008605,0x4c0298029f029102850284040f07be0a0f0c1e03a1085f0eea01801b,0x29902a306860eea01801c,0x294028b025d0aa50d030002ec8022,0x28b02a50aa50d0317a90002668022,0x28b001a0aa50f00045a0002630022,0x2a5001a029e0113028b028a0d030f000fe512580aa501f00abe00880b,0xc202a80c960abe00880c,0x302a800000abe00880d,0x29b029a02a600d0028d02a70fe1144817a91b960e87045a0c44018223,0x29402ab025d0c44018225,0xb6003002a2003b00ba028f13af14a40a110b48061d01da05aa000c1b,0x2502ad078005aa000c1c,0x29700b7003d02a4029202910de60c2f0b4808631a130c1e1008010c1b]
private def page96 : Pages := .branch page94 page95
private def page97 : Pages := .page #[0x18b001a0a030f0004fc0002630022,0x19e001a01990113018b018a0bc70f000fc712580a0302920a0a00880b,0xc201a10c960a0a00880c,0x301a100000a0a00880d,0x1710196019f00d0018d01a00fc514ea15cb1b960de704fc0c28018223,0x19201a401c30c28018225,0x19f00d001900038019200b715cb1b9619f71c2401c30c2f0fb8018833,0x19501a60dee0fb8018835,0x19c0198014806a007e80002420002,0x140198000006a006a00002630002,0x1a20113028c125814e4000242000a,0x3019900000fc70fc7000266800a,0x19d001009ff000009ff000266801a,0x4c01a801ac018f01850184040f07e809ff0c2a039b08410ee401801b,0x1a901ad06a00ee401801c,0x1a701a301c90a090bd30002ec8022]
private def page98 : Pages := .page #[0x390039e0a231022010c1d,0x397039603a0003803860385190f1b2c1a451c2402d30cbb10ac018833,0x39803a103e210ac018834,0x38b03a10dc610ac018835,0x38a002f1cf51e00010a0002c80042,0x2f03a41e00010a1f0a0002420042,0x3a0003800c803a5038b038a1a451c241d0b1f0a0dc61cf51046018c43,0x3a203a60cc91046018c44,0x5a03a61e001046018c45,0x39a011301041258135c000242000a,0x4c038c0390039f03930392040f078c0a230c0203ad088d0efa01801b,0x38d03aa06680efa01801c,0x3d03aa0b480efa01801d,0x3a3039b02e50b270e0d0002ec8022,0x3a3001a02e50f000c1a0002e10022,0x3ae001a0c1a0f001b1a0002420022]
private def page99 : Pages := .branch page97 page98
private def page100 : Pages := .branch page96 page99
private def page101 : Pages := .branch page92 page100
private def page102 : Pages := .page #[0x304350436045c0433001a0000007e0b590bca10590f000232000223,0x45b04600e8f0232000225,0x45b001a04610113043604350e8f0f0010c112580b59007e0b6200880b,0x45c04620bca0b6200880c,0x3046200000b6200880d,0x44e04400d921a5706630004f48032,0x44404400d1f1a5713bb0004d58032,0x44b0442148a075e1be80002420032,0x466044b0374043d0465043b13bb148a0a230b340663019605f8000c1b,0x4420468075e05f8000c1c,0x4650442001004690466043d0663075e0000016613bb0b340976008c1b,0x44b046a148a0976008c1c,0x44e0444045304590440043f0d920d1f0b3408ad1a570bd8103c010c1b,0x467046c1be8103c010c1c,0x390046c0a23103c010c1d,0x464045c0466044b045b04420b610bca13bb148a0e8f075e07be000833]
private def page103 : Pages := .branch page16 page102
private def page104 : Pages := .page #[0x3024e0014024502420241000002220000013e0fd9068e0bce000203,0x113026012580bce000204,0x470260040f0bce000205,0x24600100a0900000a09000266801a,0x1002530047026102460245000001e6040f068a0a09013e0a0e008603,0x3b02640b480a0e008604,0x14026400000a0e008605,0x4c025c0263025502490248040f07cc0a090c22039f08550ee801801b,0x25d0267068e0ee801801c,0x258024f022f0a730ca30002ec8022,0x24f02690a730ca317170002668022,0x24f001a0a730f00048c0002630022,0x269001a02620113024f024e0ca30f000fdd12580a7302220a8c00880b,0xc2026c0c960a8c00880c,0x3026c00000a8c00880d,0x25f025e026a00d00251026b0fd9147a17171b960e51048c0c3c018223]
private def page105 : Pages := .branch page103 page104
private def page106 : Pages := .page #[0x4c0155015c014e00e00143040f07f009fb0c36039108310ede01801b,0x156016006a40ede01801c,0x3d01600b480ede01801d,0x148013209fd0bb515b30002668022,0x148001a09fd0f0005020002630022,0x1580157016300d0014a01640fc314f015b31b960dc305020c26018223,0x151016501ad0c26018225,0x15400b7003d0161014f014e0df40c2f0b48083919e70c360ff6010c1b,0x3801671c240ff6010c1c,0x15c016709fb0ff6010c1d,0x16300d001690038015100b715b31b9619f11c2401ad0c2f0fb0018833,0x154016a0df40fb0018835,0x169003800c800c70154015319f11c241d0b1f620df41c3b1010018c43,0xb7016c0c2f1010018c44,0x5a016c1e001010018c45,0x15e015a014a06a207ec0002420002]
private def page107 : Pages := .page #[0x38035f1c241018010c1c,0x34b035f0a1f1018010c1d,0x3550354036100380340033f18cd1b461a371c2402b90c9310a0018833,0x356036203f610a0018834,0x34303620ddc10a0018835,0x342002f1cb71e0001480002c80042,0x2f03651e0001481f480002420042,0x361003800c80366034303421a371c241d0b1f480ddc1cb7102e018c43,0x36303670ca9102e018c44,0x5a03671e00102e018c45,0x34d03490126066a07900002420002,0x1403490000066a066a0002630002,0x3580113013012581388000242000a,0x3034a00000ffd0ffd000266800a,0x303580014034d034a034900000130000001260ffd066a0bf0000203,0x113036e12580bf0000204]
private def page108 : Pages := .branch page106 page107
private def page109 : Pages := .branch page105 page108
private def page110 : Pages := .page #[0x3d00df0b480eda01801d,0x1800d6077f0b6112e10002668022,0xda007300e0007200e10042003307800391078012e1096c0f4e010803,0x4c00e2040f0f4e010805,0xd6001a000900dc001800d40b610f000eff138c077f05e208c800880b,0xc200e40c9608c800880c,0x300e4000008c800880d,0xe600c20015003b00d600de08c70c96095b0b480b61020e0b8e00081b,0x1000e700000b8e00081d,0xe300d000bd003800da00b7135d1b9619cd1c2400330c2f0e82018833,0xcc00e90dfe0e82018835,0x300e50014003f0009000d000003ce000001ec0eff07800b60000203,0x4700eb040f0b60000205,0x50022000300e500dd00dc000005a4000003ce1973138c0a9600040b,0x700ed1e000a9600040c,0xec00ed0f6f0a9600040d]
private def page111 : Pages := .page #[0x4db04df1e3e0308011034,0x4d104e004dc04db04ae04ad1a851b361dc11e3e0d801dc1108a018c43,0x4d704e10d51108a018c44,0x5a04e11e00108a018c45,0x4b804b200c0066207220002420002,0x1404b6000004fb04fb0002668002,0x1404b20000066206620002630002,0x304c5001404b804c304b200000038000000c0118706620bf8000203,0x11304e712580bf8000204,0x4b900100a2700000a27000266801a,0x4b904cc0a2700c8095f000263001a,0x4ce00100aae00000aae000247801a,0x1404b804b904ce04b604cc000000c00a270aae04fb00c8057400001b,0x1004ec0000057400001d,0x1004cc04ed04e804b904b8000000c8057306600a2700c00a28008603,0x4ce04ee0aae0a28008604]
private def page112 : Pages := .branch page110 page111
private def page113 : Pages := .page #[0x2c100100a1500000a15000266801a,0x1002d0004702de02c102c0000001d0040f06780a1501320a1a008603,0x3b02e10b480a1a008604,0x1402e100000a1a008605,0x4c02d902e002d202c402c3040f07b00a150c1803a308690eee01801b,0x2da02e4067e0eee01801c,0x3d02e40b480eee01801d,0x2d502cc02890ad30d5d0002ec8022,0x2d5001a02890f000c760002e10022,0x2e8001a0c760f001b760002420022,0x2cc02e70ad30d5d18310002668022,0x2cc001a0ad30f00042c0002630022,0x2e7001a02df011302cc02cb0d5d0f000fef12580ad301b80aea00880b,0x2e802ec0c760aea00880c,0x302ec00000aea00880d,0x2dc02db02ea02e902ce02eb0fe9141018311b760ec3042c0c6a018223]
private def page114 : Pages := .branch page112 page113
private def page115 : Pages := .page #[0x1ac01de09ff0ffc010c1d,0x1d700d001e0003801c900b716131b9619fb1c2401db0c2f0fd6018833,0x19501e10dee0fd6018835,0x1d201cf0146069c07e20002420002,0x1401cf0000069c069c0002630002,0x1da0113026e125814c6000242000a,0x301d000000fcb0fcb000266800a,0x301da001401d201d001cf0000026e000001460fcb069c0bbe000203,0x11301e712580bbe000204,0x4701e7040f0bbe000205,0x1d501df08450c2801f00004d0001a,0x1d300100a0100000a01000266801a,0x1001ea004701e801d301d2000001f0040f069a0a0101460a04008603,0x3b01ec0b480a04008604,0x1401ec00000a04008605,0x4c01e301eb01df018501d5040f07e20a010c28039b08450ee601801b]
private def page116 : Pages := .page #[0x4c038c039003d303c703c6040f078c0a230bfa03b308930efe01801b,0x38d03e006680efe01801c,0x3d03e00b480efe01801d,0x3d703cf03090b3f0e490002ec8022,0x3d7001a03090f000bf60002e10022,0x3e4001a0bf60f001af60002420022,0x3cf03e30b3f0e4919890002668022,0x3cf001a0b3f0f0003c00002630022,0x3e3001a0370011303cf03ce0e490f000fff12580b3f00c60b4a00880b,0x3e403e80bf60b4a00880c,0x303e800000b4a00880d,0x38f03df03e603e503d103e70fff131e19891af60fd903c00cee018223,0x3d703eb03090cee018225,0x3de03d40daa1a4d06510004f48032,0x3de03d6003d03e103d403d30daa0cef0b4808951a4d0bfa102e010c1b,0x3803ee1c24102e010c1c]
private def page117 : Pages := .branch page115 page116
private def page118 : Pages := .branch page114 page117
private def page119 : Pages := .branch page109 page118
private def page120 : Pages := .branch page101 page119
private def page121 : Pages := .branch page82 page120
private def page122 : Pages := .page #[0x40e03f20010040000b6003b0659077e000001b013af0b48095e008c1b,0x3fb041014a2095e008c1c,0x3fe03f4003d040203f003ef0da00d010b4808971a510bf61030010c1b,0x40f04121c201030010c1c,0x39004120a231030010c1d,0x40b040500b603fb040403f20b510be813af14a20e61077e078e000833,0x1a04150f00078e000834,0x40704060414040f03f503f419ab1ae81a531c2003170d0110c8018833,0x408041703b610c8018834,0x3fe04170da010c8018835,0x3fd002f1d611e00009e0002c80042,0x3fd002d1d6100001d610002c58042,0x2f041a1e00009e1e9e0002420042,0x41b002d1d6100001d610002668042,0x2d041a040e0416041b03fb0000009e065907721d6114a20966009033,0x2f041e1e000966009034]
private def page123 : Pages := .branch page23 page122
private def page124 : Pages := .page #[0x1fe01f701f30a370c2b0002ec8022,0x1f702100a370c2b16630002668022,0x1f7001a0a370f0004c80002630022,0x210001a0208011301f701f60c2b0f000fd112580a37025e0a4800880b,0xc202130c960a4800880c,0x3021300000a4800880d,0x2050204021100d001f902120fcd14b616631b960e1504c80c30018223,0x1fe021601f30c30018225,0x20100b7003d020f01fc01fb0dec0c2f0b48084b19ff0c260ffe010c1b,0x20a02180a030ffe010c1d,0x21100d00219003801fe00b716631b961a011c2401f30c2f0ff4018833,0x201021a0dec0ff4018835,0x20c02070142069607d80002420002,0x1402070000069606960002630002,0x2140113024e125814a6000242000a,0x3020800000fd10fd1000266800a]
private def page125 : Pages := .branch page123 page124
private def page126 : Pages := .page #[0x10a010f128a0ba8000204,0x47010f040f0ba8000205,0x501080003010d010b010a000002d2000002d61afb128a0ba800040b,0x701121e000ba800040c,0x11101120fb70ba800040d,0x1000de004701100015003f0000020e040f06e2095b01ec09d2008603,0x3b01150b4809d2008604,0x140115000009d2008605,0x10e00e809bf0b8d154d0002668022,0x10e001a09bf0f0005400002630022,0xe8001a01110113010e010d0b8d0f000fb7125809bf02d609e200880b,0xc2011a0c9609e200880c,0x3011a000009e200880d,0x11c00c20117003b00e800de09e10c9609d10b480b8d020e0bac00081b,0x10011d00000bac00081d,0x11800d000bd0038010400b7154d1b9619cd1c2401310c2f0f84018833]
private def page127 : Pages := .page #[0x5a04e204e3050a050f05001e001ddb0d760d611ddb1b2a035c011033,0x50e05101e24035c011034,0x50805101aa1035c011035,0x50805110512050e04e304e21aa11ac81dfd1e240d761ddb1096018c43,0x50a05130d611096018c44,0x5a05131e001096018c45,0x304fb001404ef04f904e80000001e0000008611e906600bfc000203,0x113051612580bfc000204,0x1404ef04b9050404ed0502000000860a270a720573007005e400001b,0x100518000005e400001d,0x1005020519051704b904ef0000007005e3065c0a2700860a2a008603,0x504051a0a720a2a008604,0x14051a00000a2a008605,0x50a05110d611ac806b20004d00032,0x51505080d6a1aa1069b0004f48032,0x51505110d6a1ac814180004f10032]
private def page128 : Pages := .branch page126 page127
private def page129 : Pages := .page #[0x30b030f0c640afc00880c,0x3030f00000afc00880d,0x2ff02fe030d030c02f0030e0fef13e4186f1b640ef304160c80018223,0x2f80312029b0c80018225,0x2fb02f50de01a2306210004f48032,0xb600300306003b031402f213af14a40a1b0b48062101c805bc000c1b,0x250315078005bc000c1c,0x2fb02f7003d030802f502f40de00c510b4808771a230c161012010c1b,0x3803171c241012010c1c,0x30303170a191012010c1d,0x30d030c0319003802f802f7186f1b641a2b1c24029b0c51108c018833,0x30e031a0416108c018834,0x2fb031a0de0108c018835,0x319003800c800c702fb02fa1a2b1c241d0b1f620de01c711022018c43,0x31b031d0c751022018c44,0x5a031d1e001022018c45]
private def page130 : Pages := .branch page128 page129
private def page131 : Pages := .branch page125 page130
private def page132 : Pages := .page #[0x489001a048f0113046404630ea50f00111d12580b6100680b6a00880b,0x48a04900bbc0b6a00880c,0x3049000000b6a00880d,0x47c046e0d8a1a5f066b0004f48032,0x472046e0d2f1a5f13c70004d58032,0x4790470147407421bb60002420032,0x49404790374046b0493046913c714740a230b14066b0166061e000c1b,0x47004960742061e000c1c,0x4930470001004970494046b066b07420000012413c70b14098c008c1b,0x47904981474098c008c1c,0x47c047204810487046e046d0d8a0d2f0b1408d91a5f0bac104c010c1b,0x495049a1bb6104c010c1c,0x390049a0a23104c010c1d,0x492048a04940479048904700b690bbc13c714740ea5074207e2000833,0x1a049d0f0007e2000834,0x493049e0489001a0494048a066b071e0ea50f0013c70bbc0862008c23]
private def page133 : Pages := .branch page26 page132
private def page134 : Pages := .page #[0x25b00b7003d0284027502740de80c2f0b48085f1a0d0c201006010c1b,0x3802901c241006010c1c,0x27f02900a0d1006010c1d,0x28700d002920038027700b7175f1b961a131c2402470c2f1046018833,0x25b02930de81046018835,0x292003800c800c7025b025a1a131c241d0b1f620de81c47101a018c43,0xb702950c2f101a018c44,0x5a02951e00101a018c45,0x281027d0138068607be0002420002,0x14027d0000068606860002630002,0x28a011301f012581448000242000a,0x3027e00000fe10fe1000266800a,0x3028a00140281027e027d000001f0000001380fe106860bd6000203,0x113029c12580bd6000204,0x47029c040f0bd6000205,0x28200100a0f00000a0f000266801a]
private def page135 : Pages := .branch page133 page134
private def page136 : Pages := .page #[0x172018e09fd0ffa010c1d,0x18700d001900038018100b715bf1b9619f71c2401bf0c2f0fb4018833,0x16e01910df00fb4018835,0x190003800c800c7016e016d19f71c241d0b1f620df01c3f1012018c43,0xb701930c2f1012018c44,0x5a01931e001012018c45,0x18a01130292125814ea000242000a,0x3018a0014015e015b015a000002920000014a0fc506a20bb8000203,0x113019712580bb8000204,0x470197040f0bb8000205,0x184018f08410c2a01f40004d0001a,0x10019a00470198015f015e000001f4040f06a009fd014a0a00008603,0x3b019b0b480a00008604,0x14019b00000a00008605,0x192018b01c30a030bc70002ec8022,0x18b019e0a030bc715cb0002668022]
private def page137 : Pages := .page #[0x37400100a2300000a23000266801a,0x4c038c0390038203510376040f078c0a230c0803ab08890ef601801b,0x38d039106680ef601801c,0x3d03910b480ef601801d,0x386037e02d30b1d0df10002ec8022,0x386001a02d30f000c2c0002e10022,0x395001a0c2c0f001b2c0002420022,0x37e03940b1d0df1190f0002668022,0x37e001a0b1d0f0003e20002630022,0x394001a03700113037e037d0df10f000fff12580b1d011e0b2800880b,0x39503990c2c0b2800880c,0x3039900000b2800880d,0x38f038e03970396038003980fff1376190f1b2c0f7303e20cc0018223,0x386039c02d30cc0018225,0x38b0385003d0392038303820dc60cbb0b48088d1a3d0c081022010c1b,0x38039e1c241022010c1c]
private def page138 : Pages := .branch page136 page137
private def page139 : Pages := .branch page135 page138
private def page140 : Pages := .branch page131 page139
private def page141 : Pages := .page #[0x1404270000041b041b0002668002,0x30435001404290433036f0000007e00000120105906680bf2000203,0x113045112580bf2000204,0x43d00100b3400000b34000247801a,0x1404290374043d0427043b000001200a230b34041b0196044600001b,0x1004540000044600001d,0x10043b045504520374042900000196044506660a2301200a24008603,0x43d04560b340a24008604,0x450044f0390043f042c042b041b07880a230bd803bf089b0f1601801b,0x38d045806680f1601801c,0x45304580b340f1601801d,0x445043603350b590e8f0002ec8022,0x445001a03350f000bca0002e10022,0x45c001a0bca0f001aca0002420022,0x436045b0b590e8f19e90002668022,0x436001a0b590f0003a60002630022]
private def page142 : Pages := .branch page28 page141
private def page143 : Pages := .page #[0x23f023e024b00d00231024c0fd5149016d51b960e3b04a20c38018223,0x238025002190c38018225,0xb600300246003b00ba023313af14a40a090b48061d01ea059a000c1b,0x2502520780059a000c1c,0x23b00b7003d0248023602350dea0c2f0b4808551a050c241002010c1b,0x3802541c241002010c1c,0x24302540a071002010c1d,0x24b00d002560038023800b716d51b961a091c2402190c2f101a018833,0x23b02570dea101a018835,0x256003800c800c7023b023a1a091c241d0b1f620dea1c451018018c43,0xb702590c2f1018018c44,0x5a02591e001018018c45,0x2450241013e068e07cc0002420002,0x1402410000068e068e0002630002,0x24e011302221258147a000242000a,0x3024200000fd90fd9000266800a]
private def page144 : Pages := .branch page142 page143
private def page145 : Pages := .page #[0x14400d0014f0038013600b715ad1b9619e71c2401a10c2f0fac018833,0xcc01500dfe0fac018835,0x14f003800c800c700cc00cb19e71c241d0b1f620dfe1c31100c018c43,0xb701520c2f100c018c44,0x5a01521e00100c018c45,0x140013c014c06a407f00002420002,0x14013c000006a406a40002630002,0x14701130298125814f0000242000a,0x3013d00000fc30fc3000266800a,0x3014700140140013d013c000002980000014c0fc306a40bb6000203,0x113015912580bb6000204,0x470159040f0bb6000205,0x141001009fb000009fb000266801a,0x10014c0047015a0141014000000200040f06a209fb014c09fe008603,0x3b015d0b4809fe008604,0x14015d000009fe008605]
private def page146 : Pages := .page #[0x345034f066e0ef401801c,0x3d034f0b480ef401801d,0x340033502b90b090dc30002ec8022,0x340001a02b90f000c460002e10022,0x353001a0c460f001b460002420022,0x33503520b090dc318cd0002668022,0x335001a0b090f0003f60002630022,0x352001a034a0113033503340dc30f000ffd12580b09014a0b1600880b,0x35303570c460b1600880c,0x3035700000b1600880d,0x347034603550354033703560ff913a218cd1b460f3f03f60ca4018223,0x340035a02b90ca4018225,0x343033d0ddc1a31062b0004f48032,0xb60030034e003b035c033a13af14a40a210b48062b01bc05c6000c1b,0x25035d078005c6000c1c,0x343033f003d0350033d033c0ddc0c930b4808851a310c0e1018010c1b]
private def page147 : Pages := .branch page145 page146
private def page148 : Pages := .branch page144 page147
private def page149 : Pages := .page #[0xc2001a0c960f001b960002420022,0xc4007300cf007200b3004200be0780037307801243096c0ed0010803,0x4c00d1040f0ed0010805,0xa1001a00090008001800020ab10f000eff14a4077f078006b400880b,0xc200d30c9606b400880c,0x1800c20015003b00a100cd077f0c96095b0b480ab1022a0b6200081b,0x1000d500000b6200081d,0xcc00b7003d004300bd00c00dfe0c2f0b48081d19cd0c720fe8010c1b,0x3800d71c240fe8010c1c,0xd200d000bd003800c400b712df1b9619cd1c2400be0c2f0e32018833,0xcc00d90dfe0e32018835,0x50022000300d4000a0008000005a4000005e2185b14a40a7400040b,0x700db1e000a7400040c,0x900db0eff0a7400040d,0x4300d8081d0c3c020e0004d0001a,0x4c0042003200d800cf0043040f096c095b0c3c0373081d0eda01801b]
private def page150 : Pages := .page #[0x4ca04cf1b721062010c1c,0x39004cf0a231062010c1d,0x4c604be04c904a904bd04c70b710baa13d9145a0ebf07180808000833,0x1a04d20f000808000834,0x4c804d304bd001a04c904be067706f80ebf0f0013d90baa086e008c23,0x4c604d40b71086e008c25,0x4c004bf04d104ca04a304a21a291aaa1a851b7203550d4110e8018833,0x4c104d6039610e8018834,0x4ae04d60d8010e8018835,0x4ad002f1dc11e00003e0002c80042,0x4ad002d1dc100001dc10002c58042,0x2f04d91e00003e1e3e0002420042,0x4da002d1dc100001dc10002668042,0x2d04d904c804d304da04a90000003e067706f81dc1145a09c2009033,0x2f04dd1e0009c2009034,0x5a04ad04ae04d704dc04ca1e001dc10d800d511dc11b720308011033]
private def page151 : Pages := .branch page149 page150
private def page152 : Pages := .page #[0x2502cf078005b0000c1c,0x2b600b7003d02c302b102b00de40c2f0b4808691a170c1c100c010c1b,0x3802d11c24100c010c1c,0x2be02d10a11100c010c1d,0x2c802c702d3003802b300b717ef1b8c1a1d1c2402730c2f106e018833,0x2b602d40de4106e018835,0x2d3003800c800c702b602b51a1d1c241d0b1f620de41c4b101e018c43,0xb702d60c2f101e018c44,0x5a02d61e00101e018c45,0x2c002bc0132067e07b00002420002,0x1402bc0000067e067e0002630002,0x2cb011301b812581410000242000a,0x302bd00000fe90fe9000266800a,0x302cb001402c002bd02bc000001b8000001320fe9067e0be0000203,0x11302dd12580be0000204,0x4702dd040f0be0000205]
private def page153 : Pages := .branch page151 page152
private def page154 : Pages := .page #[0x4701ce040f0bbc000205,0x1001bf004701cf019d019c000001f2040f069c09ff01480a02008603,0x3b01d10b480a02008604,0x1401d100000a02008605,0x4c01ca01ac018f018501ae040f07e609ff0c2a039b08430ee401801b,0x1cb01d4069e0ee401801c,0x1c901c501db0a1b0bf70002ec8022,0x1c501d60a1b0bf716130002668022,0x1c5001a0a1b0f0004e40002630022,0x1d6001a01d0011301c501c40bf70f000fcb12580a1b027a0a2800880b,0xc201d90c960a2800880c,0x301d900000a2800880d,0x1cd01cc01d700d001c701d80fc914d216131b960dfb04e40c2c018223,0x1c901dc01db0c2c018225,0x19500b7003d01d501b8018f0dee0c2f0b48084519f90c2a0ffc010c1b,0x3801de1c240ffc010c1c]
private def page155 : Pages := .page #[0x38f03c403cb03ca03b603cc0fff133e19611b060fb503cc0ce0018223,0x3bc03d002f90ce0018225,0x3c303bb003d03c603b903b80db20cdb0b4808931a490bfe102a010c1b,0x3803d21c24102a010c1c,0x39003d20a23102a010c1d,0x3cb03ca03d4003803bc03bb19611b061a4d1c2402f90cdb10bc018833,0x3cc03d503cc10bc018834,0x3c303d50db210bc018835,0x3c2002f1d291e0000d60002c80042,0x3c2002d1d2900001d290002c58042,0x2f03d81e0000d61ed60002420042,0x3d9002d1d2900001d290002668042,0x3d4003803db03da03c303c21a4d1c241d291ed60db21d291056018c43,0x3d603dc0cef1056018c44,0x5a03dc1e001056018c45,0x3ce011300c61258131e000242000a]
private def page156 : Pages := .branch page154 page155
private def page157 : Pages := .branch page153 page156
private def page158 : Pages := .branch page148 page157
private def page159 : Pages := .branch page140 page158
private def page160 : Pages := .page #[0x40b042d0b510e7919cb0002668022,0x40b001a0b510f0003ae0002630022,0x3040a040b042e0423001a000000960b510bd810110f0001e0000223,0x42d04320e7901e0000225,0x42d001a04330113040b040a0e790f00105912580b5100960b5a00880b,0x42e04340bd80b5a00880c,0x3043400000b5a00880d,0x42204140d981a53065d0004f48032,0x41804140d111a5313b30004d58032,0x41f0416149a07721c0c0002420032,0x438041f037404110437042413b3149a0a230b44065d01ac05dc000c1b,0x416043a077205dc000c1c,0x43704160010043b04380411065d07720000019613b30b440966008c1b,0x41f043c149a0966008c1c,0x42204180425042b041404130d980d110b44089b1a530bf01034010c1b,0x439043e1c0c1034010c1c]
private def page161 : Pages := .branch page34 page160
private def page162 : Pages := .page #[0x21f021e022b00d00217022c0fd114a616971b960e2304b80c34018223,0x21b023002070c34018225,0xb600300227003b00ba022313af14a40a070b48061d01ec0596000c1b,0x25023207800596000c1c,0x20100b7003d0229021901fb0dec0c2f0b48084f1a010c261000010c1b,0x3802341c241000010c1c,0x22402340a051000010c1d,0x22b00d002360038021b00b716971b961a051c2402070c2f1006018833,0x20102370dec1006018835,0x236003800c800c7020102001a051c241d0b1f620dec1c431016018c43,0xb702390c2f1016018c44,0x5a02391e001016018c45,0x22602210140069207d20002420002,0x1402210000069206920002630002,0x22e0113023812581490000242000a,0x3022200000fd50fd5000266800a]
private def page163 : Pages := .branch page161 page162
private def page164 : Pages := .page #[0x120012f01850c1a018225,0x12e00c20129003b011e00de09f70c9609f90b480bab020e0bb600081b,0x10013100000bb600081d,0xb600300129003b00ba00de13af14a409f90b48061d020e057c000c1b,0x2501330780057c000c1c,0x12a00d000bd0038012000b7158d1b9619cd1c2401850c2f0fa0018833,0xcc01350dfe0fa0018835,0x1280125014e06a807f60002420002,0x140125000006a806a80002630002,0x12d0113029e125814f6000242000a,0x3012600000fbf0fbf000266800a,0x3012d00140128012601250000029e0000014e0fbf06a80bb4000203,0x113013b12580bb4000204,0x47013b040f0bb4000205,0x129001009f9000009f9000266801a,0x1001340047013c0129012800000204040f06a409f9014e09fc008603]
private def page165 : Pages := .page #[0x32f001a0c540f001b540002420022,0x311032e0afb0da718a30002668022,0x311001a0afb0f0004040002630022,0x32e001a03260113031103100da70f000ff912580afb01680b0a00880b,0x32f03330c540b0a00880c,0x3033300000b0a00880d,0x323032203310330031303320ff513c018a31b540f1b04040c94018223,0x31c033602ab0c94018225,0x31f03190dde1a2b06270004f48032,0xb60030032a003b0338031613af14a40a1f0b48062701c405c4000c1b,0x250339078005c4000c1c,0x31f031b003d032c031903180dde0c750b48087f1a2b0c121016010c1b,0x38033b1c241016010c1c,0x327033b0a1b1016010c1d,0x3310330033d0038031c031b18a31b541a311c2402ab0c751098018833,0x332033e04041098018834]
private def page166 : Pages := .branch page164 page165
private def page167 : Pages := .branch page163 page166
private def page168 : Pages := .page #[0xaf00a90091003800ad003912411dc818991c2401c40b370dc6018833,0x9a00b00f880dc6018835,0xb10073009c007200af004201c20780032f07801241096c0e34010803,0x4c00b2040f0e34010805,0xb300a90091003800b1003912431dc818991c2401c20b370dc8018833,0x9a00b40f880dc8018835,0x13af018031,0xb6002513af07800c2f0002630032,0xb600300031002f00a2004b13af14a41c131e0004890370061e000c43,0x2500b80780061e000c44,0x2d00b80000061e000c45,0x2d00b900ba00250031003000000162061d07801c1314a4095c009033,0xb600bb13af095c009035,0xb600ba13af061d19cd0002668032,0x3000ba14a4061d0e860002478032,0xbe00b7003d004300bd00900e860c2f0b48081d19cd0ce60fb2010c1b]
private def page169 : Pages := .page #[0x1404830000049504950002668002,0x3049100140485048f045200000052000000f0111d06660bf6000203,0x11304b112580bf6000204,0x37404970a23012408ff000263001a,0x49900100ae800000ae8000247801a,0x1404850374049904830497000000f00a230ae80495012404fc00001b,0x1004b5000004fc00001d,0x10049704b604b2037404850000012404fb06620a2300f00a28008603,0x49904b70ae80a28008604,0x1404b700000a28008605,0x4b004af0390049b048804b3049507560a230b6a042b08ff0f8401801b,0x47f04ba06660f8401801c,0x4b404ba0ae80f8401801d,0x4a3049203550b690ebf0002ec8022,0x4a3001a03550f000baa0002e10022,0x4be001a0baa0f001aaa0002420022]
private def page170 : Pages := .branch page168 page169
private def page171 : Pages := .page #[0x3802af1c241008010c1c,0x29f02af0a0f1008010c1d,0x2a600d002b10038029400b717a91b961a171c24025d0c2f105a018833,0x29702b20de6105a018835,0x2b1003800c800c7029702961a171c241d0b1f620de61c49101c018c43,0xb702b40c2f101c018c44,0x5a02b41e00101c018c45,0x2a1029d0136068207b80002420002,0x14029d0000068206820002630002,0x2a9011301d812581430000242000a,0x3029e00000fe50fe5000266800a,0x302a9001402a1029e029d000001d8000001360fe506820bda000203,0x11302bb12580bda000204,0x4702bb040f0bda000205,0x2a200100a1100000a11000266801a,0x1002ae004702bc02a202a1000001d6040f067e0a1101360a16008603]
private def page172 : Pages := .branch page170 page171
private def page173 : Pages := .page #[0x1a301af0a090bd315dd0002668022,0x1a3001a0a090f0004f60002630022,0x1af001a0199011301a301a20bd30f000fc712580a09028c0a1200880b,0xc201b20c960a1200880c,0x301b200000a1200880d,0x1ab01aa01b000d001a501b10fc714e415dd1b960deb04f60c2a018223,0x1a701b501c90c2a018225,0x19500b7003d01ae0190018f0dee0c2f0b48084319f70c2a0ffa010c1b,0x1ac01b709ff0ffa010c1d,0x1b000d001b8003801a700b715dd1b9619f91c2401c90c2f0fc0018833,0x19501b90dee0fc0018835,0x1b301130284125814dc000242000a,0x301b30014019c0199019800000284000001480fc706a00bba000203,0x11301bc12580bba000204,0x4701bc040f0bba000205,0x1ae018f08430c2a01f20004d0001a]
private def page174 : Pages := .page #[0x39b03ad0b270e0d19350002668022,0x39b001a0b270f0003d80002630022,0x3ad001a03700113039b039a0e0d0f000fff12580b2701040b3400880b,0x3ae03b20c1a0b3400880c,0x303b200000b3400880d,0x38f03a903b003af039d03b10fff135c19351b1a0f9303d80cd0018223,0x3a303b502e50cd0018225,0x3a803a2003d03ab03a0039f0dba0cc90b4808911a450c021026010c1b,0x3803b71c241026010c1c,0x39003b70a231026010c1d,0x3b003af03b9003803a303a219351b1a1a491c2402e50cc910b4018833,0x3b103ba03d810b4018834,0x3a803ba0dba10b4018835,0x3a7002f1d0f1e0000f00002c80042,0x3a7002d1d0f00001d0f0002c58042,0x2f03bd1e0000f01ef00002420042]
private def page175 : Pages := .branch page173 page174
private def page176 : Pages := .branch page172 page175
private def page177 : Pages := .branch page167 page176
private def page178 : Pages := .page #[0x1a046f0f0007be000834,0x45e045d046e04670445044419e91aca1a5f1be803350d1f10d6018833,0x45f047103a610d6018834,0x44e04710d9210d6018835,0x44d002f1d8d1e0000720002c80042,0x44d002d1d8d00001d8d0002c58042,0x2f04741e0000721e720002420042,0x475002d1d8d00001d8d0002668042,0x2d0474046504700475044b00000072066307421d8d148a098c009033,0x2f04781e00098c009034,0x46e046704770476044e044d1a5f1be81d8d1e720d921d8d1076018c43,0x472047a0d2f1076018c44,0x5a047a1e001076018c45,0x45704520110066607760002420002,0x1404550000044504450002668002,0x1404520000066606660002630002]
private def page179 : Pages := .branch page39 page178
private def page180 : Pages := .page #[0x258026f022f0c3c018225,0xb600300266003b00ba025313af14a40a0d0b48061d01e605a2000c1b,0x250271078005a2000c1c,0x25b00b7003d0268025602550de80c2f0b4808591a090c221004010c1b,0x3802731c241004010c1c,0x26302730a091004010c1d,0x26a00d002750038025800b717171b961a0d1c24022f0c2f1030018833,0x25b02760de81030018835,0x2650261013a068a07c40002420002,0x1402610000068a068a0002630002,0x26d0113020a12581462000242000a,0x3026200000fdd0fdd000266800a,0x3026d00140265026202610000020a0000013a0fdd068a0bd2000203,0x113027c12580bd2000204,0x47027c040f0bd2000205,0x26600100a0d00000a0d000266801a]
private def page181 : Pages := .branch page179 page180
private def page182 : Pages := .page #[0x14015a000006a206a20002630002,0x3015b00000fc50fc5000266800a,0x15f001009fd000009fd000266801a,0x4c016f0172016801620161040f07ec09fd0c2e039508390ee201801b,0x170017306a20ee201801c,0x3d01730b480ee201801d,0x16b014801bb09fd0bb90002ec8022,0x148017609fd0bb915b70002668022,0x176001a015b0113014801470bb90f000fc5125809fd02980a0000880b,0xc201780c960a0000880c,0x3017800000a0000880d,0x1710157017700d0016601640fc514f015b71b960dd305020c28018223,0x16b017b01bb0c28018225,0x16e00b7003d0174016901680df00c2f0b48083f19f10c2e0ff8010c1b,0x38017d1c240ff8010c1c,0x172017d09fd0ff8010c1d]
private def page183 : Pages := .page #[0x47036e040f0bf0000205,0x34e00100a2100000a21000266801a,0x10035e0047036f034e034d000001ba040f06680a2101260a24008603,0x3b03720b480a24008604,0x14037200000a24008605,0x4c036a0371036003510350040f07900a210c0c03ab08850ef401801b,0x36b0375066a0ef401801c,0x364035902c30b150dd90002ec8022,0x364001a02c30f000c3c0002e10022,0x378001a0c3c0f001b3c0002420022,0x35903770b150dd918ef0002668022,0x359001a0b150f0003ea0002630022,0x377001a03700113035903580dd90f000fff12580b1501300b1e00880b,0x378037c0c3c0b1e00880c,0x3037c00000b1e00880d,0x36d036c037a0379035b037b0ffd138818ef1b3c0f5d03ea0cb0018223]
private def page184 : Pages := .branch page182 page183
private def page185 : Pages := .branch page181 page184
private def page186 : Pages := .page #[0xe600e808c70b8d14550002668022,0xe6001a08c70f0006380002630022,0xe8001a00ec00ee00e600e50b8d0f000f6f136a08c703ce090e00880b,0xc200f20c96090e00880c,0x300f20000090e00880d,0xf000d000bd003800ea00b714551b9619cd1c2400830c2f0f0c018833,0xcc00f50dfe0f0c018835,0xf300ee0388136a16f2000242000a,0x300ec00000f6f0f6f000266800a,0x300ee0000136a136a000263000a,0xf300ec03880f6f0be7000247800a,0x300f30014003f00ec000d00000388000001ec0f6f07800b76000203,0x4700fb040f0b76000205,0x50022000300f300ef00ee000005a4000003881a05136a0a9600040b,0xfc00fd0f850a9600040d,0xf400e8090d0b8d149b0002668022]
private def page187 : Pages := .page #[0x4e504e404e904d004bc04ea04fb07220a270b10049b095f0fd401801b,0x4e604f006620fd401801c,0x4eb04f00aae0fd401801d,0x4d804c603670b710ed90002ec8022,0x4d8001a03670f000b980002e10022,0x4f4001a0b980f001a980002420022,0x4c604f30b710ed91a4b0002668022,0x4c6001a0b710f00038e0002630022,0x304c504c604f404c3001a000000380b710b9811870f000310000223,0x4f304f80ed90310000225,0x4f3001a04f9011304c604c50ed90f0011e912580b7100380b7a00880b,0x4f404fa0b980b7a00880c,0x304fa00000b7a00880d,0x4d704de0d51143e06ec0002c80032,0x4e304d10d761a8506870004f48032,0x4d704d10d511a8513eb0004d58032]
private def page188 : Pages := .branch page186 page187
private def page189 : Pages := .page #[0x2d502ef02890c6a018225,0xb6003002e3003b00ba02d013af14a40a190b48061d01d005b8000c1b,0x2502f1078005b8000c1c,0x2d800b7003d02e502d302d20de20c2f0b48086f1a1d0c18100e010c1b,0x3802f31c24100e010c1c,0x2e002f30a15100e010c1d,0x2ea02e902f5003802d500b718311b761a231c2402890c2f107e018833,0x2eb02f6042c107e018834,0x2d802f60de2107e018835,0x2f5003800c800c702d802d71a231c241d0b1f620de21c4d1020018c43,0x2f702f90c511020018c44,0x5a02f91e001020018c45,0x2e202de012e067807a60002420002,0x1402de0000067806780002630002,0x2ed0113018c125813e4000242000a,0x302df00000fef0fef000266800a]
private def page190 : Pages := .branch page188 page189
private def page191 : Pages := .page #[0x1e401ef069c0ee601801c,0x3d01ef0b480ee601801d,0x1e201db01e70a270c0f0002ec8022,0x1db01f20a270c0f16370002668022,0x1db001a0a270f0004d80002630022,0x1f2001a01e9011301db01da0c0f0f000fcd12580a27026e0a3800880b,0xc201f50c960a3800880c,0x301f500000a3800880d,0x1e601e501f300d001dd01f40fcb14c616371b960e0704d80c2e018223,0x1e201f801e70c2e018225,0x19500b7003d01f001e001df0dee0c2f0b48084919fb0c280ffe010c1b,0x3801fa1c240ffe010c1c,0x1eb01fa0a010ffe010c1d,0x1f300d001fc003801e200b716371b9619ff1c2401e70c2f0fe2018833,0x19501fd0dee0fe2018835,0x1fc003800c800c70195019419ff1c241d0b1f620dee1c411014018c43]
private def page192 : Pages := .page #[0x39003ee0a23102e010c1d,0x3ea03e400b6003003e300250b490bf613af14a40e4907800782000833,0x1a03f10f000782000834,0x3e603e503f0003803d703d619891af61a511c2403090cef10c2018833,0x3e703f303c010c2018834,0x3de03f30daa10c2018835,0x3dd002f1d451e0000ba0002c80042,0x3dd002d1d4500001d450002c58042,0x2f03f61e0000ba1eba0002420042,0x3f7002d1d4500001d450002668042,0x2d03f603ed03f203f70030000000ba0651077e1d4514a4095e009033,0x2f03fa1e00095e009034,0x3f0003803f903f803de03dd1a511c241d451eba0daa1d451060018c43,0x3f403fc0d011060018c44,0x5a03fc1e001060018c45,0x3e9011300ac12581304000242000a]
private def page193 : Pages := .branch page191 page192
private def page194 : Pages := .branch page190 page193
private def page195 : Pages := .branch page185 page194
private def page196 : Pages := .branch page177 page195
private def page197 : Pages := .branch page159 page196
private def page198 : Pages := .branch page121 page197
private def data2 : Reader 9 := page198.read (by decide)
private def assumptions2 : List (Fact 9) := [(.bound 3 (.pos .diff) (-1039)),(.bound 6 (.neg .y) (-2520)),(.bound 2 (.pos .y) 361)]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part2_144 : Segment initial assumptions2 data2 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part2_192 : Segment initial assumptions2 data2 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part2_240 : Segment initial assumptions2 data2 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part2_288 : Segment initial assumptions2 data2 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part2_336 : Segment initial assumptions2 data2 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part2_384 : Segment initial assumptions2 data2 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part2_432 : Segment initial assumptions2 data2 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part2_480 : Segment initial assumptions2 data2 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part2_528 : Segment initial assumptions2 data2 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part2_576 : Segment initial assumptions2 data2 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part2_624 : Segment initial assumptions2 data2 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part2_672 : Segment initial assumptions2 data2 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part2_720 : Segment initial assumptions2 data2 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part2_768 : Segment initial assumptions2 data2 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part2_816 : Segment initial assumptions2 data2 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part2_864 : Segment initial assumptions2 data2 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part2_912 : Segment initial assumptions2 data2 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part2_960 : Segment initial assumptions2 data2 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part2_1008 : Segment initial assumptions2 data2 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem part2_1056 : Segment initial assumptions2 data2 1056 1104 := segment_of_test 1056 48 (by decide +kernel)
private theorem part2_1104 : Segment initial assumptions2 data2 1104 1152 := segment_of_test 1104 48 (by decide +kernel)
private theorem part2_1152 : Segment initial assumptions2 data2 1152 1200 := segment_of_test 1152 48 (by decide +kernel)
private theorem part2_1200 : Segment initial assumptions2 data2 1200 1248 := segment_of_test 1200 48 (by decide +kernel)
private theorem part2_1248 : Segment initial assumptions2 data2 1248 1296 := segment_of_test 1248 48 (by decide +kernel)
private theorem part2_1296 : Segment initial assumptions2 data2 1296 1317 := segment_of_test 1296 21 (by decide +kernel)
private theorem leaf2 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 3) (.pos .diff) (-1039)) (hr2 : Upper (p 6) (.neg .y) (-2520)) (hl3 : Upper (p 2) (.pos .y) 361) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=1316) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part2_0 (append_segment part2_48 part2_96)) (append_segment (append_segment part2_144 part2_192) (append_segment part2_240 part2_288))) (append_segment (append_segment part2_336 (append_segment part2_384 part2_432)) (append_segment (append_segment part2_480 part2_528) (append_segment part2_576 part2_624)))) (append_segment (append_segment (append_segment part2_672 (append_segment part2_720 part2_768)) (append_segment (append_segment part2_816 part2_864) (append_segment part2_912 part2_960))) (append_segment (append_segment part2_1008 (append_segment part2_1056 part2_1104)) (append_segment (append_segment part2_1152 part2_1200) (append_segment part2_1248 part2_1296))))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> assumption
private def page199 : Pages := .page #[0x3e903fe09f11040010c1d,0x3f503d100b6035603cf00250af90bf013af142a0db3078007b4000833,0x1a04010f0007b4000834,0x3fd0401065b07b4000835,0x3fd04020403001a00b603d1065b074c0e0f0f0013af0bf00850008c23,0x3560404142a0850008c24,0x3f103f00400035703d300b718731af01a311baa02890c2f10a6018833,0x3f20406044010a6018834,0x3dd04060de210a6018835,0x3da03d70403001a03d5040511ed15400e0f0f00140b0bda099a008e23,0x3f504090af9099a008e25,0x3fa0021040a007f03d803d70e550f00149316801aa1154008c8000a3b,0x1e040b1e0008c8000a3c,0x3da040b11ed08c8000a3d,0x40a007f00b6035603da04021493168013af142a11ed074c0ba8000e33,0x3fd040e065b0ba8000e35]
private def page200 : Pages := .branch page0 page199
private def page201 : Pages := .page #[0x1e401fe1105083a000a3d,0x1fd007f00b6003001e400250fdf168013af14a4110507800b02000e33,0xba0201061d0b02000e35,0x1f301eb02f012be15ae000242000a,0x301eb000012be12be000263000a,0x301f3001401ee01c901e9000002f0000001aa0fad072a0ba2000203,0x1eb020512be0ba2000204,0x470205040f0ba2000205,0x10801f8000301f301ec01eb02d3040e000002f01aef12be0b4a00040b,0x702081e000b4a00040c,0x20702080fb10b4a00040d,0x1000de0047020601ef01ee0000020e040f071c099d01aa09a8008603,0x3b020b0b4809a8008604,0x14020b000009a8008605,0x1f401d809a50b9d15430002668022,0x1f4001a09a50f00055a0002630022]
private def page202 : Pages := .branch page200 page201
private def page203 : Pages := .page #[0xf4001a090d0f0005f20002630022,0xf800f700ff00d000fa01000f6f16f2149b1b960be705f20bd2018223,0xf60101010d0bd2018225,0xff00d000bd003800f600b7149b1b9619cd1c24010d0c2f0f30018833,0xcc01030dfe0f30018835,0x300fc00000f850f85000266800a,0x10500f700ff00d0010201000f8516f2149b1b960cdf05f20be8018223,0x104010601310be8018225,0x2d3018011,0x1f001e00fe000700230022167f1e001a1b1e00095b05a4095c008a13,0x108010902d3095c008a15,0x38,0x10a00210080007f001f010b0c2f0f000eff1680167f1680061e000a3b,0xc6010c10b3061e000a3d,0x10d001e00fe0007010a002216d11e001a1b1e000c2f05a4099a008a13,0x21010e0f00099a008a14]
private def page204 : Pages := .page #[0x35604c5142a06f41b1e0002420032,0x4ff035604ef04bf04fe04bc13cb142a0a110a6e06730090067a000c1b,0x4c5050106f4067a000c1c,0x1005010000067a000c1d,0x50304c50010050204ff04bf067906f40000007a13cb0a6e09c6008c1b,0x3560504142a09c6008c1c,0x4ef05040a1109c6008c1d,0x4dc04ca04ea04f104c304c20d940d1d0a6e09ab1a790abc1080010c1b,0x50005071b1e1080010c1c,0x4e905070a0d1080010c1d,0x4f804c80506035604c604c50b4f0bc213d7142a0e7d06f40818000833,0x1a050a0f000818000834,0x503050a06790818000835,0x503050b050c001a050604c8067906e80e910f0013d70bc20870008c23,0x356050d142a0870008c24,0x4f404f30509050004cb04ca19c31ac21a8d1b1e03350d1d10e8018833]
private def page205 : Pages := .branch page203 page204
private def page206 : Pages := .page #[0x2102ff0f000b52008a14,0x10802ff02d30b52008a15,0x2f002ed02fe001a02eb00c2117515660ba90f0010bf0c960700008e23,0x2fc030209c90700008e25,0x30100210303007f02ee02ed0e250f0010c916801a0b1566089a000a3b,0x2f003041175089a000a3d,0x303007f00b6003002f0002510c9168013af14a4117507800b5c000e33,0xba0306061d0b5c000e35,0x2fb02f502cc12961562000242000a,0x302f300000fb90fb9000266800a,0x302f5000012961296000263000a,0x302fb001402f802f302f2000002cc0000017e0fb906ee0baa000203,0x2f5030b12960baa000204,0x1000de0047030c02f902f80000020e040f06ec09c9017e09cc008603,0x3b030d0b4809cc008604,0x14030d000009cc008605]
private def page207 : Pages := .branch page205 page206
private def page208 : Pages := .branch page202 page207
private def page209 : Pages := .page #[0x4700442047c03560440043f0b390bd013b1142a0e49071c07fe000833,0x1a04800f0007fe000834,0x4790480066b07fe000835,0x47904810482001a047c0442066b07020e690f0013b10bd00862008c23,0x3560483142a0862008c24,0x46c046b047f047604450444196b1ad01a611b4602f90cc110dc018833,0x46d048503de10dc018834,0x45504850dc210dc018835,0x449007f047004840447001a14eb16800b390bc8121b0f000416000e23,0x48204880e690416000e25,0x489044b0482001a04490484127f15320e690f0014eb0bc809e4008e23,0x470048a0b3909e4008e25,0x4750021048b007f044c044b0e6b0f00151d16801ae9153208dc000a3b,0x1e048c1e0008dc000a3c,0x489048c127f08dc000a3d,0x2f04501e0000fe1efe0002420042]
private def page210 : Pages := .branch page3 page209
private def page211 : Pages := .page #[0x27c007f00b60030026000251079168013af14a4115107800b40000e33,0xba0280061d0b40000e35,0x270026802da12a4157e000242000a,0x3026600000fb50fb5000266800a,0x30268000012a412a4000263000a,0x302700014026b02660265000002da0000018e0fb507040ba6000203,0x268028512a40ba6000204,0x1080277000302700269026802d303ce000002da1b1112a40b6000040b,0x702871e000b6000040c,0x26602870fb50b6000040d,0x1000de00470286026c026b0000020e040f06fe09b9018e09be008603,0x3b028a0b4809be008604,0x14028a000009be008605,0x271027509bb0ba515610002668022,0x271001a09bb0f0005440002630022,0x275001a02660288027102700ba50f000fb512a009bb02da09c200880b]
private def page212 : Pages := .branch page210 page211
private def page213 : Pages := .page #[0x17c007f00b6003000c600250f0d168013af14a410b307800a9c000e33,0xba0180061d0a9c000e35,0x1700168031412de15f2000242000a,0x3016600000fa30fa3000266800a,0x30168000012de12de000263000a,0x301700014016b0166016500000314000001ce0fa3075a0b98000203,0x168018512de0b98000204,0x470185040f0b98000205,0x1080177000301700169016802d3045a000003141ac512de0b2e00040b,0x701881e000b2e00040c,0x18701880fa70b2e00040d,0x1000de00470186016c016b0000020e040f0746097901ce0988008603,0x3b018b0b480988008604,0x14018b00000988008605,0x171017509810b9515170002668022,0x171001a09810f00057e0002630022]
private def page214 : Pages := .page #[0x53d001a0b5f0f0003a00002630022,0x57c001a056d056f053d053c0ecb0f0011f912700b5f004c0b6e00880b,0x57d05810b940b6e00880c,0x3058100000b6e00880d,0x5530580053f056a057f0568036b03a011bf12741a2b12c007d601080b,0x57e05841a9407d601080c,0x5690585057f057e053f058011e512be1a2b1a9411bf03a00e90018223,0x5530586036b0e90018225,0x55a001e05700007054205411c371e001d891e000ea303300bdc008a13,0x2105880f000bdc008a14,0x108058802d30bdc008a15,0x564054d0d741a9b06930004f48032,0x552054d0d3b1a9b13eb0004d58032,0x560054f142606d81afe0002420032,0x58c056005780549058b057113eb14260a190a5c06930060068c000c1b,0x54f058e06d8068c000c1c]
private def page215 : Pages := .branch page213 page214
private def page216 : Pages := .page #[0x14036b0000053305330002668002,0x303730014036d02f30339000001fe000001020fb906ea0bd4000203,0x323038112940bd4000204,0x36b038105330bd4000205,0x108034f000303730324032302d303a6000001fe1b2512940b6c00040b,0x383038411070b6c00040d,0x100359036b0382030f036d0000017a053306c009cb010209ea008603,0x35b03860ace09ea008604,0x140386000009ea008605,0x380037f03250376036f0368053307ec09cb0bb0044d08510faa01801b,0x341038906ea0faa01801c,0x36903890ace0faa01801d,0x37403780a1d0ca916c70002668022,0x374001a0a1d0f0004e20002630022,0x378001a03830323037403730ca90f00110712940a1d01fe0a6e00880b,0x361038e0c1c0a6e00880c]
private def page217 : Pages := .branch page215 page216
private def page218 : Pages := .branch page212 page217
private def page219 : Pages := .branch page208 page218
private def page220 : Pages := .page #[0x438043e066507e4000835,0x438043f0440001a00b604050665071c0e490f0013af0bda085a008c23,0x3560441142a085a008c24,0x42a0429043d04340408040719091ada1a4d1b7602c30c6510c8018833,0x42b0443040610c8018834,0x43504430dce10c8018835,0x40a007f042e0442040f001a149316800b210bd012030f0003d2000e23,0x44004460e4903d2000e25,0x447040c0440001a040a0442121b15380e490f0014930bd009ca008e23,0x42e04480b2109ca008e25,0x43300210449007f040d040c0e5b0f0014eb16801ab5153808ce000a3b,0x1e044a1e0008ce000a3c,0x447044a121b08ce000a3d,0x2f04111e00012e1f2e0002420042,0x413002d1d3300001d330002668042,0xb603560413002f0438041113af142a1d331e000665012e061e000c43]
private def page221 : Pages := .branch page5 page220
private def page222 : Pages := .page #[0x222023e11330860000a3d,0x23d007f00b60030022200251037168013af14a4113307800b26000e33,0xba0241061d0b26000e35,0x231022902e412b01594000242000a,0x30229000012b012b0000263000a,0x302310014022c02070227000002e40000019a0fb107140ba4000203,0x229024512b00ba4000204,0x470245040f0ba4000205,0x108023800030231022a022902d303ea000002e41b0112b00b5600040b,0x702481e000b5600040c,0x24702480fb30b5600040d,0x1000de00470246022d022c0000020e040f070c09ad019a09b4008603,0x3b024b0b4809b4008604,0x14024b000009b4008605,0x232023609b10ba315550002668022,0x232001a09b10f00054e0002630022]
private def page223 : Pages := .branch page221 page222
private def page224 : Pages := .page #[0x108013e02d30a64008a15,0x13700d000bd0038012c00b714d31b9619cd1c24013f0c2f0f4c018833,0xcc01410dfe0f4c018835,0x14000210080007f012e010b0d370f000eff1680180116800798000a3b,0x1e01431e000798000a3c,0xc6014310b30798000a3d,0x13a013503341306163a000242000a,0x3013300000f970f97000266800a,0x30135000013061306000263000a,0x3013a0014003f0133000d00000334000001ec0f9707800b8e000203,0x135014913060b8e000204,0x470149040f0b8e000205,0x108013f0003013a0136013502d3049c000003341a9113060b1200040b,0x7014c1e000b1200040c,0x14b014c0f9d0b1200040d,0x1000de0047014a0015003f0000020e040f0778095b01ec0962008603]
private def page225 : Pages := .page #[0x518001e052a000704fd04fc1be51e001d711e000e97033c0bd0008a13,0x2105400f000bd0008a14,0x108054002d30bd0008a15,0x51e05090d801a8d06870004f48032,0x51005090d2d1a8d13dd0004d58032,0x356050b142a06e81b120002420032,0x5440356053205050543052b13dd142a0a150a64068700780680000c1b,0x50b054606e80680000c1c,0x543050b0010054705440505068706e80000006813dd0a6409ce008c1b,0x3560548142a09ce008c1c,0x53205480a1509ce008c1d,0x51e0510052d0534050905080d800d2d0a6409c51a8d0a9e108a010c1b,0x545054b1b12108a010c1c,0x52c054b0a11108a010c1d,0x53d0537054a03560536050b0b5f0bac13e3142a0ea306e80828000833,0x1a054e0f000828000834]
private def page226 : Pages := .branch page224 page225
private def page227 : Pages := .page #[0x30e0339017c06ea08660002420002,0x140339000006ea06ea0002630002,0x33f001e03240007032c032b1a191e001b251e000e2903aa0b58008a13,0x2103420f000b58008a14,0x108034202d30b58008a15,0x3440021033d007f033f03320e2b0f0010d116801a19156208a0000a3b,0x1e03451e0008a0000a3c,0x3350345117b08a0000a3d,0x335034602fe001a033d00c2117b15600ba90f0010d10c960708008e23,0x314034809cb0708008e25,0x349007f00b600300335002510d3168013af14a4117b07800b60000e33,0xba034a061d0b60000e35,0x34400210349007f034703460e2b0f0010d316801a1b156008a0000a3b,0x34b034c117d08a0000a3d,0x34d001e03240007034403431a1d1e001b251e000e2b03a80b5a008a13,0x21034e0f000b5a008a14]
private def page228 : Pages := .branch page226 page227
private def page229 : Pages := .branch page223 page228
private def page230 : Pages := .page #[0x4ab04be0a0d09bc008c1d,0x497048604a604ad047f047e0dae0cfd0a8209831a610aea1070010c1b,0x4ba04c11b2c1070010c1c,0x4a404c10a091070010c1d,0x4b4048404c00356048204810b450bc813c9142a0e690702080c000833,0x1a04c40f00080c000834,0x4bd04c40671080c000835,0x4bd04c504c6001a04c00484067106f40e7d0f0013c90bc80868008c23,0x35604c7142a0868008c24,0x4b004af04c304ba0487048619a31ac81a791b2c03190cfd10e4018833,0x4b104c903c610e4018834,0x49704c90dae10e4018835,0x48b007f04b404c80489001a151d16800b450bc2127f0f000436000e23,0x4c604cc0e7d0436000e25,0x4cd048d04c6001a048b04c812b315240e7d0f00151d0bc209fc008e23,0x4b404ce0b4509fc008e25]
private def page231 : Pages := .branch page72 page230
private def page232 : Pages := .page #[0x2b002a802d0129c156c000242000a,0x302a600000fb70fb7000266800a,0x302a80000129c129c000263000a,0x302b0001402ab02a602a5000002d0000001860fb706f80ba8000203,0x2a802c3129c0ba8000204,0x10802b5000302b002a902a802d303bc000002d01b1b129c0b6600040b,0x702c51e000b6600040c,0x2a602c50fb70b6600040d,0x1000de004702c402ac02ab0000020e040f06f409c1018609c6008603,0x3b02c80b4809c6008604,0x1402c8000009c6008605,0x2b1029509c50ba7156d0002668022,0x2b1001a09c50f00053a0002630022,0x2c102c002cb00d002b302cc0fb7156c156d1b960da5053a0c1a018223,0x2b802cd01910c1a018225,0x2bd001e02c7000702b602b519f51e001b1d1e000e1703bc0b4c008a13]
private def page233 : Pages := .branch page231 page232
private def page234 : Pages := .page #[0x1e01bf1e000806000a3c,0x1a201bf10e10806000a3d,0x1be007f00b6003001a200250f85168013af14a410e107800ad8000e33,0xba01c2061d0ad8000e35,0x1b201aa02fe12cc15ca000242000a,0x301a800000fab0fab000266800a,0x301aa000012cc12cc000263000a,0x301b2001401ad01a801a7000002fe000001b40fab07360b9e000203,0x1aa01c712cc0b9e000204,0x4701c7040f0b9e000205,0x10801b9000301b201ab01aa02d3043e000002fe1adf12cc0b3800040b,0x701ca1e000b3800040c,0x1c901ca0fad0b3800040d,0x1000de004701c801ae01ad0000020e040f072e099301b4099a008603,0x3b01cd0b48099a008604,0x1401cd0000099a008605]
private def page235 : Pages := .page #[0x5bf05a505b6059105be05b113fb141a0a1b0a4c069d004806a2000c1b,0x59705c006c406a2000c1c,0x1005c0000006a2000c1d,0x5c20597001005c105bf059106a106c40000002213fb0a4c09e6008c1b,0x5a505c3141a09e6008c1c,0x5b605c30a1b09e6008c1d,0x5bd05b805c505a505b705970b770b841401141a0ee906c40852000833,0x1a05c60f000852000834,0x5c205c606a10852000835,0x5c205c705c8001a05c505b806a106ae0ef30f0014010b840898008c23,0x5a505c9141a0898008c24,0x5bd05c90b770898008c25,0x5a8002f1de31e00001c0002c80042,0x5a8002d1de300001de30002c58042,0x5cb05a505cd002f05c205cc140f141a1de31e0006a1001c06b6000c43,0x5c705ce06ae06b6000c44]
private def page236 : Pages := .branch page234 page235
private def page237 : Pages := .page #[0x39d03bf0bfe0ac000880c,0x303bf00000ac000880d,0x3ad03ac03bd03bc03ae03be1107144217a71afe0f5904920db8018223,0x39f03c2023d0db8018225,0x3a4001e03b40007039303921a7f1e001c871e000e45038e0b78008a13,0x2103c40f000b78008a14,0x10803c402d30b78008a15,0x3560396142a06390df00002478032,0xb6035603b8035b0396039513af142a09f10ace063901460646000c1b,0x2503c807800646000c1c,0x1003c800000646000c1d,0x3c700b7036903ba039903980df00c2f0ace08f919eb0b8a1036010c1b,0x35703cb1baa1036010c1c,0x3b503cb09e91036010c1d,0x3c1039d00b60356039b00250abf0bfe13af142a0d390780076e000833,0x3ca03ce0645076e000835]
private def page238 : Pages := .branch page236 page237
private def page239 : Pages := .branch page233 page238
private def page240 : Pages := .branch page229 page239
private def page241 : Pages := .branch page219 page240
private def page242 : Pages := .page #[0x7041f1e000b7a00040c,0x41e041f11270b7a00040d,0x3ec001009ff000009ff000266801a,0x1003fc036b041d03ec03eb000001240533069609ff00ce0a06008603,0x35b04230ace0a06008604,0x14042300000a06008605,0x3800417042203ff03ef03ee0533076c09ff0b6a04f3090d0fc601801b,0x4180426069e0fc601801c,0x36904260ace0fc601801d,0x405001a0bda0f001ada0002420022,0x3f504030af90e0f19090002668022,0x3f5001a0af90f0004060002630022,0x403001a041e042003f503f40e0f0f00112712860af900f60b2200880b,0x405042c0bda0b2200880c,0x3042c00000b2200880d,0x41a0419042a042903f7042b1121138019091ada105304060de4018223]
private def page243 : Pages := .branch page11 page242
private def page244 : Pages := .page #[0x202021e111f084c000a3d,0x21d007f00b60030020200251011168013af14a4111f07800b16000e33,0xba0221061d0b16000e35,0x211020902ea12b615a0000242000a,0x3020700000fb10fb1000266800a,0x30209000012b612b6000263000a,0x302110014020c02070206000002ea000001a00fb1071c0ba2000203,0x209022612b60ba2000204,0x108021800030211020a020902d303fc000002ea1afb12b60b5000040b,0x702281e000b5000040c,0x20702280fb10b5000040d,0x1000de00470227020d020c0000020e040f071409a701a009ae008603,0x3b022b0b4809ae008604,0x14022b000009ae008605,0x212021609ab0ba1154d0002668022,0x212001a09ab0f0005540002630022]
private def page245 : Pages := .branch page243 page244
private def page246 : Pages := .page #[0x108011a000301170115011402d3051e0000036c1a3b134a0ad800040b,0x701201e000ad800040c,0x11f01200f8d0ad800040d,0x11800e809290b8d14b70002668022,0x118001a09290f0005d60002630022,0xe8001a011f0121011801170b8d0f000f8d13280929036c094600880b,0xc201250c96094600880c,0x301250000094600880d,0x11d001e01220007011b011a17a11e001a651e000cb5051e0a2a008a13,0x2101280f000a2a008a14,0x108012802d30a2a008a15,0x12300d000bd0038010400b714b71b9619cd1c2401310c2f0f3e018833,0xcc012b0dfe0f3e018835,0x12a00210080007f011d010b0cfd0f000eff168017a11680074e000a3b,0xc6012d10b3074e000a3d,0x1260121035013281678000242000a]
private def page247 : Pages := .page #[0x1404ec000005e905e90002668002,0x1404e40000068406840002630002,0x4f704e70072127812ea000242000a,0x304e5000011c111c1000266800a,0x304e7000012781278000263000a,0x304f7001404ee04e504e4000000720000005c11c106840bfc000203,0x4e7052512780bfc000204,0x4ec052505e90bfc000205,0x10804fc000304f704e804e702d3033c000000721d4912780b8c00040b,0x705281e000b8c00040c,0x527052811e50b8c00040d,0x4f1050809ab0a9e00780004d0001a,0x4ef00100a1100000a11000266801a,0x50500100a6400000a64000247801a,0x1404ee04ef050504ec052b0000005c0a110a6405e9007805fc00001b,0x10052e000005fc00001d]
private def page248 : Pages := .branch page246 page247
private def page249 : Pages := .page #[0x307031e1179089c000a3d,0x31302f502ca12961560000242000a,0x10803180003031302f602f502d303ac000002ca1b2312960b6c00040b,0x703221e000b6c00040c,0x2f303220fb90b6c00040d,0x30f001009cb000009cb000266801a,0x31402fe09cb0ba915750002668022,0x314001a09cb0f0005340002630022,0x3090321032600d0031603270fb9156015751b960daf05340c1c018223,0x31b032801950c1c018225,0x320001e03240007031903181a151e001b251e000e2703ac0b56008a13,0x21032a0f000b56008a14,0x108032a02d30b56008a15,0x32600d000bd0038031b00b715751b9619cd1c2401950c2f0f96018833,0xcc032d0dfe0f96018835,0x307031f02fe001a031d00c2117915640ba90f0010cb0c960704008e23]
private def page250 : Pages := .branch page248 page249
private def page251 : Pages := .branch page245 page250
private def page252 : Pages := .page #[0x464049e05830bfa000205,0x10804740003046f0460045f02d30368000000961ca712840b8000040b,0x704a11e000b8000040c,0x4a004a1117d0b8000040d,0x46700100a0900000a09000266801a,0x46704780a0900b00959000263001a,0x47b00100a8200000a82000247801a,0x1404660467047b046404780000009c0a090a82058300b005c600001b,0x1004a7000005c600001d,0x10047804a8049f04670466000000b005c5068a0a09009c0a0e008603,0x47b04a90a820a0e008604,0x1404a900000a0e008605,0x499049804a4047e046a04a50583072a0a090aea05390959101201801b,0x49a04ac068e101201801c,0x4a604ac0a82101201801d,0x484001a0bc80f001ac80002420022]
private def page253 : Pages := .branch page14 page252
private def page254 : Pages := .page #[0x29c007f00b60030028100251095168013af14a4115d07800b4a000e33,0xba02a0061d0b4a000e35,0x290028802d412a01574000242000a,0x30288000012a012a0000263000a,0x302900014028b02660286000002d40000018a0fb506fe0ba8000203,0x28802a412a00ba8000204,0x4702a4040f0ba8000205,0x1080297000302900289028802d303c4000002d41b1512a00b6400040b,0x702a71e000b6400040c,0x2a602a70fb70b6400040d,0x1000de004702a5028c028b0000020e040f06f809bd018a09c2008603,0x3b02aa0b4809c2008604,0x1402aa000009c2008605,0x291029509c10ba715690002668022,0x291001a09c10f00053e0002630022,0x295001a02a602a8029102900ba70f000fb7129c09c102d409c600880b]
private def page255 : Pages := .branch page253 page254
private def page256 : Pages := .page #[0x181019e10b907f8000a3d,0x19d007f00b60030018100250f59168013af14a410b907800ac4000e33,0xba01a1061d0ac4000e35,0x1910189030612d215d8000242000a,0x3018700000fa70fa7000266800a,0x30189000012d212d2000263000a,0x301910014018c0187018600000306000001c00fa707460b9c000203,0x18901a612d20b9c000204,0x4701a6040f0b9c000205,0x108019800030191018a018902d3044a000003061ad512d20b3400040b,0x701a91e000b3400040c,0x1a801a90fab0b3400040d,0x1000de004701a7018d018c0000020e040f0736098701c00994008603,0x3b01ac0b480994008604,0x1401ac00000994008605,0x1920196098f0b9915290002668022]
private def page257 : Pages := .page #[0x2f059e1e0000381e380002420042,0x59f002d1dc700001dc70002668042,0x59a0560059f002f058b059e13f714261dc71e00069300380692000c43,0x59705a206c40692000c44,0x2d05a3058b0597059f056000000032069306c41dc7142609e6009033,0x2f05a41e0009e6009034,0x59a05a413f709e6009035,0x595058d05a105a0056405631aa71afe1dc71e380d741dc71094018c43,0x59c05a70d4f1094018c44,0x5a05a71e001094018c45,0x587000311fb000011fb0002ec800a,0x305820014057705aa056c000000260000004211fb06760bfe000203,0x56f05ab12700bfe000204,0x57505ab06090bfe000205,0x1080589000305820570056f02d30324000000261d8912700b9400040b,0x705ae1e000b9400040c]
private def page258 : Pages := .branch page256 page257
private def page259 : Pages := .page #[0x3670352039b001a037c039d11c5155e0d390f00125d0bfe08ce008e23,0x39003a00a6d08ce008e25,0x393002103a1007f037e03520e450f00133b16801a67155e08ba000a3b,0x1e03a21e0008ba000a3c,0x36703a211c508ba000a3d,0x3a1007f00b6035603670025133b168013af142a11c507800ba8000e33,0x39603a506390ba8000e35,0x399035700c800c700cc00cb19eb1baa1d0b1f620dfe1c31100e018c43,0xb703a70c2f100e018c44,0x5a03a71e00100e018c45,0x387038200e406c007a40002420002,0x140382000006c006c00002630002,0x38f032301ae12941442000242000a,0x30383000011071107000266800a,0x38f038301ae11070f59000247800a,0x3038f0014038703830382000001ae000000e4110706c00be0000203]
private def page260 : Pages := .branch page258 page259
private def page261 : Pages := .branch page255 page260
private def page262 : Pages := .branch page251 page261
private def page263 : Pages := .page #[0x45d045e112b0b7c00040d,0x42500100a0500000a05000266801a,0x43a00100aa600000aa6000247801a,0x1404240425043a036b0437000000c80a050aa6053300e6058400001b,0x1004630000058400001d,0x1004370464045c04250424000000e60583068e0a0500c80a0a008603,0x43a04650aa60a0a008604,0x14046500000a0a008605,0x38004560461043c042804270533075e0a050b2804f709270fe001801b,0x457046806960fe001801c,0x46204680aa60fe001801d,0x442001a0bd00f001ad00002420022,0x42e04400b210e49196b0002668022,0x42e001a0b210f0003de0002630022,0x440001a045d045f042e042d0e490f00112b12840b2100b80b3a00880b,0x442046e0bd00b3a00880c]
private def page264 : Pages := .branch page16 page263
private def page265 : Pages := .page #[0xba025f061d0b34000e35,0x251024902de12aa1588000242000a,0x3024700000fb30fb3000266800a,0x30249000012aa12aa000263000a,0x302510014024c02470246000002de000001940fb3070c0ba6000203,0x249026412aa0ba6000204,0x470264040f0ba6000205,0x108025600030251024a024902d303da000002de1b0912aa0b5c00040b,0x702671e000b5c00040c,0x26602670fb50b5c00040d,0x1000de00470265024d024c0000020e040f070409b3019409ba008603,0x3b026a0b4809ba008604,0x14026a000009ba008605,0x252023609b70ba3155b0002668022,0x252001a09b70f0005480002630022,0x236001a02660268025202510ba30f000fb512a409b702de09bc00880b]
private def page266 : Pages := .branch page264 page265
private def page267 : Pages := .page #[0xc6015e10b307c8000a3d,0x155014d032212ee1610000242000a,0x3014b00000f9d0f9d000266800a,0x3014d000012ee12ee000263000a,0x3015500140150014b014a00000322000001e60f9d07780b94000203,0x14d016412ee0b94000204,0x470164040f0b94000205,0x108015a00030155014e014d02d30474000003221aaf12ee0b2200040b,0x701671e000b2200040c,0x16601670fa30b2200040d,0x1000de00470165015101500000020e040f075a096101e6097a008603,0x3b016a0b48097a008604,0x14016a0000097a008605,0x15600e809730b8d15010002668022,0x156001a09730f00058c0002630022,0xe8001a01660168015601550b8d0f000fa312de09730322098200880b]
private def page268 : Pages := .page #[0x2f055f1e0009da009034,0x54a055f13e309da009035,0x54d0545055e055d051e051d1a9b1b121dad1e520d801dad108c018c43,0x55205620d3b108c018c44,0x5a05621e00108c018c45,0x5310526004e067c06ca0002420002,0x14052f000005fb05fb0002668002,0x1405260000067c067c0002630002,0x53c0529004c127412c0000242000a,0x30527000011e511e5000266800a,0x30529000012741274000263000a,0x3053c00140531052705260000004c0000004e11e5067c0bfe000203,0x529056b12740bfe000204,0x52f056b05fb0bfe000205,0x10805410003053c052a052902d303300000004c1d7112740b9000040b,0x7056e1e000b9000040c]
private def page269 : Pages := .branch page267 page268
private def page270 : Pages := .page #[0xba0025035f001a00b600c2061d07800c230f0013af0c96080e008c23,0x3560360142a080e008c24,0x32600d000bd0357032e00b715751b9619cd1baa01970c2f0fc8018833,0xcc03620dfe0fc8018835,0x34b0352035f001a03550361117d155e0c230f0010d70c1c07a8008e23,0x314036409cb07a8008e25,0x365007f00b60356034b00251173168013af142a117d07800ba8000e33,0xba0366061d0ba8000e35,0x30f035909cb017a0851000263001a,0x35b00100ace00000ace000247801a,0x14030e030f035b004703590000017c09cb0ace040f017a053400001b,0x10036a0000053400001d,0x100359036b0339030f030e0000017a053306ea09cb017c09cc008603,0x35b036c0ace09cc008604,0x4c03400325035d00e00368040f086609cb0bc2039108510f1c01801b,0x369036e0ace0f1c01801d]
private def page271 : Pages := .branch page269 page270
private def page272 : Pages := .branch page266 page271
private def page273 : Pages := .page #[0x4b304a2008212801302000242000a,0x304a00000117d117d000266800a,0x304a2000012801280000263000a,0x304b3001404aa04a0049f0000008200000074117d068a0bfc000203,0x4a204e312800bfc000204,0x4a804e305c50bfc000205,0x10804b8000304b304a304a202d3034c000000821cfd12800b8800040b,0x704e61e000b8800040c,0x4e504e611c10b8800040d,0x4ab00100a0d00000a0d000266801a,0x4bf00100a6e00000a6e000247801a,0x1404aa04ab04bf04a804bc000000740a0d0a6e05c5009005ea00001b,0x1004eb000005ea00001d,0x1004bc04ec04e404ab04aa0000009005e906840a0d00740a12008603,0x4bf04ed0a6e0a12008604,0x1404ed00000a12008605]
private def page274 : Pages := .branch page110 page273
private def page275 : Pages := .page #[0x702df1e000b6800040c,0x2a602df0fb70b6800040d,0x295001a02a602e002b102b00ba70f000fb7129809c502d009c800880b,0xc202e20c9609c800880c,0x302e2000009c800880d,0x2c102db02cb00d002ce02cc0fb7156a156d1b960dab053a0c1a018223,0x2d302e501930c1a018225,0x2d8001e02e1000702d102d01a031e001b1f1e000e1f03b40b50008a13,0x2102e70f000b50008a14,0x10802e702d30b50008a15,0x2da02d70295001a02d500c21171156a0ba70f0010b30c9606f8008e23,0x2e402ea09c706f8008e25,0x2e9002102eb007f02d802d70e230f0010bf16801a03156a089a000a3b,0x1e02ec1e00089a000a3c,0x2da02ec1171089a000a3d,0x2eb007f00b6003002da002510bf168013af14a4117107800b58000e33]
private def page276 : Pages := .branch page274 page275
private def page277 : Pages := .page #[0x1db002101df007f01c101c00daf0f000fa5168018e715fa0822000a3b,0x1e01e01e000822000a3c,0x1c301e010f50822000a3d,0x1df007f00b6003001c300250fa5168013af14a410f507800ae8000e33,0xba01e3061d0ae8000e35,0x1d301cb02fa12c815c2000242000a,0x301c900000fad0fad000266800a,0x301cb000012c812c8000263000a,0x301d3001401ce01c901c8000002fa000001ae0fad072e0b9e000203,0x1cb01e812c80b9e000204,0x10801da000301d301cc01cb02d30424000002fa1ae512c80b4200040b,0x701ea1e000b4200040c,0x1c901ea0fad0b4200040d,0x1000de004701e901cf01ce0000020e040f072a099901ae099e008603,0x3b01ed0b48099e008604,0x1401ed0000099e008605]
private def page278 : Pages := .page #[0x3c003b3013e128c13ca000242000a,0x303b1000011131113000266800a,0x303b30000128c128c000263000a,0x303c0001403b703b103b00000013e000000dc111306b40bee000203,0x3b303e3128c0bee000204,0x36b03e305330bee000205,0x10803c5000303c003b403b302d303880000013e1c87128c0b7600040b,0x703e61e000b7600040c,0x3e503e611210b7600040d,0x3b8001009f1000009f1000266801a,0x1003c9036b03e403b803b70000013a0533069e09f100dc0a00008603,0x35b03ea0ace0a00008604,0x1403ea00000a00008605,0x38003de03e903cc03bb03ba0533079009f10b7404eb08f90fc201801b,0x3df03ed06b40fc201801c,0x36903ed0ace0fc201801d]
private def page279 : Pages := .branch page277 page278
private def page280 : Pages := .branch page276 page279
private def page281 : Pages := .branch page272 page280
private def page282 : Pages := .branch page262 page281
private def page283 : Pages := .branch page241 page282
private def page284 : Pages := .page #[0xb6035600bc002f03fd00b913af142a1d0b1e00065b0162061e000c43,0x4020410074c061e000c44,0x2d041103fd040200bc03560000012e065b074c1d0b142a0984009033,0xb6041213af0984009035,0x400035700c800c703dd03dc1a311baa1d0b1f620de21c4d1024018c43,0x40704140c651024018c44,0x5a04141e001024018c45,0x3eb03e400ce069e076c0002420002,0x1403e40000069e069e0002630002,0x3f403e700f6128a1380000242000a,0x303e5000011211121000266800a,0x303e70000128a128a000263000a,0x303f4001403eb03e503e4000000f6000000ce1121069e0bf4000203,0x3e7041c128a0bf4000204,0x36b041c05330bf4000205,0x10803f9000303f403e803e702d3037e000000f61c97128a0b7a00040b]
private def page285 : Pages := .branch page23 page284
private def page286 : Pages := .page #[0x1d8001a0207020901f401f30b9d0f000fb112b609a502f009ac00880b,0xc202100c9609ac00880c,0x30210000009ac00880d,0x1e60203020e00d001f6020f0fad15ae15431b960d89055a0c10018223,0x1fb0213017b0c10018225,0x21200c2020d003b01d800de09ab0c9609a70b480b9d020e0ba200081b,0x10021500000ba200081d,0x200001e020a000701f901f8193f1e001afb1e000dc5040e0b04008a13,0x2102170f000b04008a14,0x108021702d30b04008a15,0x20e00d000bd003801fb00b715431b9619cd1c24017b0c2f0f80018833,0xcc021a0dfe0f80018835,0x20201ff0216001a01fd00c2111f15c60ba10f000fdf0c960666008e23,0x212021c09ab0666008e25,0x2190021021d007f020001ff0dd70f0010111680193f15c6084c000a3b,0x1e021e1e00084c000a3c]
private def page287 : Pages := .branch page285 page286
private def page288 : Pages := .page #[0x108010e02d3099a008a15,0x11000210080007f010d010b0c6d0f000eff168016d116800682000a3b,0xc6011110b30682000a3d,0x108010f000300f300fe00ee02d30566000003881a1b136a0ab600040b,0x701131e000ab600040c,0xfc01130f850ab600040d,0xe8001a00fc011400f400f30b8d0f000f85134a090d0388092a00880b,0xc201160c96092a00880c,0x301160000092a00880d,0x112001e011500070110010f17351e001a3b1e000c6d056609e2008a13,0x2101190f0009e2008a14,0x108011902d309e2008a15,0x11b00210080007f0112010b0cb50f000eff16801735168006ee000a3b,0xc6011c10b306ee000a3d,0x301170014003f00fc000d0000036c000001ec0f8507800b7e000203,0x47011e040f0b7e000205]
private def page289 : Pages := .page #[0x4f5050f03ba10e8018834,0x4dc050f0d9410e8018835,0x4cf007f04f8050e04cd001a154116800b4f0bba12b30f000450000e23,0x50c05120e910450000e25,0x51304d1050c001a04cf050e12e1150a0e910f0015410bba0a1a008e23,0x4f805140b4f0a1a008e25,0x4fd00210515007f04d204d10e970f00156916801ba9150a0904000a3b,0x1e05161e000904000a3c,0x513051612e10904000a3d,0x4db002f1d891e0000760002c80042,0x2f05191e0000761e760002420042,0x4d9002d1d8f00001d8f0002668042,0x5090500051b051a04dc04db1a8d1b1e1d8f1e760d941d891080018c43,0x510051c0d2d1080018c44,0x5a051c1e001080018c45,0x4ee04e4005c068406e00002420002]
private def page290 : Pages := .branch page288 page289
private def page291 : Pages := .page #[0x2fc02fe09c90ba915730002668022,0x2fc001a09c90f0005360002630022,0x2fe001a02f302f502fc02fb0ba90f000fb9129609c902cc09cc00880b,0xc203120c9609cc00880c,0x30312000009cc00880d,0x3090308031000d002e603110fb9156215731b960dad05360c1c018223,0x2d3031501930c1c018225,0x305001e02f60007030103001a0f1e001b231e000e2503ae0b54008a13,0x2103170f000b54008a14,0x108031702d30b54008a15,0x31000d000bd003802d300b715731b9619cd1c2401930c2f0f94018833,0xcc031a0dfe0f94018835,0x30702ed02fe001a030300c2117915660ba90f0010c90c960700008e23,0x314031c09cb0700008e25,0x3190021031d007f030502ed0e270f0010cb16801a0f1566089c000a3b,0x1e031e1e00089c000a3c]
private def page292 : Pages := .branch page290 page291
private def page293 : Pages := .branch page287 page292
private def page294 : Pages := .page #[0x452002d1d5700001d570002668042,0x47c03560452002f0479045013b1142a1d571e00066b00fe0622000c43,0x481049107020622000c44,0x2d04920479048104520356000000e0066b07021d57142a09bc009033,0x47c049313b109bc009035,0x47f04760490048f045504541a611b461d571efe0dc21cff1052018c43,0x48604950cfd1052018c44,0x5a04951e001052018c45,0x466045c009c068e072a0002420002,0x1404640000058305830002668002,0x14045c0000068e068e0002630002,0x46f045f00961284131a000242000a,0x3045d0000112b112b000266800a,0x3045f000012841284000263000a,0x3046f00140466045d045c000000960000009c112b068e0bfa000203,0x45f049e12840bfa000204]
private def page295 : Pages := .branch page26 page294
private def page296 : Pages := .page #[0xc2028f0c9609c200880c,0x3028f000009c200880d,0x2830282028d00d00273028e0fb5157e15611b960d9f05440c18018223,0x27a0292018b0c18018225,0x29100c2028c003b027500de09c10c9609bd0b480ba5020e0ba800081b,0x10029400000ba800081d,0x27f001e028900070278027719cd1e001b151e000e0503ce0b3c008a13,0x2102960f000b3c008a14,0x108029602d30b3c008a15,0x28d00d000bd0038027a00b715611b9619cd1c24018b0c2f0f8c018833,0xcc02990dfe0f8c018835,0x281027e0295001a027c00c2115d15840ba70f0010790c9606d4008e23,0x291029b09c106d4008e25,0x2980021029c007f027f027e0e0f0f001095168019cd15840886000a3b,0x1e029d1e000886000a3c,0x281029d115d0886000a3d]
private def page297 : Pages := .branch page295 page296
private def page298 : Pages := .page #[0x175001a01870189017101700b950f000fa712d209810314099000880b,0xc201900c96099000880c,0x301900000099000880d,0x1830182018e00d00173018f0fa315f215171b960d59057e0c06018223,0x17a019301630c06018225,0x19200c2018d003b017500de098f0c9609870b480b95020e0b9a00081b,0x10019500000b9a00081d,0x17f001e018a00070178017718991e001ad51e000d79045a0ab6008a13,0x2101970f000ab6008a14,0x108019702d30ab6008a15,0x18e00d000bd0038017a00b715171b9619cd1c2401630c2f0f6c018833,0xcc019a0dfe0f6c018835,0x181017e0196001a017c00c210b9161a0b990f000f0d0c9605ca008e23,0x192019c098f05ca008e25,0x1990021019d007f017f017e0d890f000f5916801899161a07f8000a3b,0x1e019e1e0007f8000a3c]
private def page299 : Pages := .page #[0x58b054f0010058f058c0549069306d80000004c13eb0a5c09da008c1b,0x5600590142609da008c1c,0x57805900a1909da008c1d,0x56405520573057a054d054c0d740d3b0a5c09d91a9b0a881092010c1b,0x58d05931afe1092010c1c,0x57205930a151092010c1d,0x583057d05920560057c054f0b6d0b9413f314260ecb06d8083c000833,0x1a05960f00083c000834,0x58b05960693083c000835,0x58b05970598001a0592057d069306c40ecf0f0013f30b94088a008c23,0x58305990b6d088a008c25,0x57f057e0595058d055305521a2b1a941aa71afe036b0d3b10f0018833,0x580059b03a010f0018834,0x564059b0d7410f0018835,0x563002f1dc71e0000380002c80042,0x563002d1dc700001dc70002c58042]
private def page300 : Pages := .branch page298 page299
private def page301 : Pages := .page #[0x3038e00000a6e00880d,0x37e001e038500070350034f1a671e001c731e000e2d03a60b72008a13,0x2103910f000b72008a14,0x108039102d30b72008a15,0xb603560388035b00ba035913af142a09e90ace061d017a063a000c1b,0x2503940780063a000c1c,0x1003940000063a000c1d,0xcc00b70369038a00bd03760dfe0c2f0ace08bf19cd0bb01020010c1b,0x35703971baa1020010c1c,0x325039709cb1020010c1d,0x390036100b60356037800250a6d0c1c13af142a0ca907800700000833,0x396039a06390700000835,0x3960025039b001a00b60361063907800d390f0013af0c1c082c008c23,0x356039c142a082c008c24,0x38c037003990357037a00b716c71b1c19eb1baa01f70c2f103c018833,0xcc039e0dfe103c018835]
private def page302 : Pages := .branch page300 page301
private def page303 : Pages := .branch page297 page302
private def page304 : Pages := .branch page293 page303
private def page305 : Pages := .page #[0x43f044f071c061e000c44,0x2d04500438043f04130356000000fe0665071c1d33142a09a8009033,0xb6045113af09a8009035,0x43d0434044e044d043504151a4d1b761d331f2e0dce1c89103e018c43,0x44404530cc1103e018c44,0x5a04531e00103e018c45,0x424041d00c80696075e0002420002,0x14041d0000069606960002630002,0x42d042000b81286133e000242000a,0x3041e000011271127000266800a,0x30420000012861286000263000a,0x3042d00140424041e041d000000b8000000c8112706960bf8000203,0x420045b12860bf8000204,0x36b045b05330bf8000205,0x10804320003042d0421042002d30378000000b81ca112860b7c00040b,0x7045e1e000b7c00040c]
private def page306 : Pages := .branch page28 page305
private def page307 : Pages := .page #[0x236001a02470249023202310ba30f000fb312aa09b102e409b800880b,0xc202500c9609b800880c,0x30250000009b800880d,0x2240243024e00d00234024f0fb1159415551b960d95054e0c14018223,0x23b025301850c14018225,0x240001e024a00070239023819931e001b091e000de903ea0b26008a13,0x2102550f000b26008a14,0x108025502d30b26008a15,0x24e00d000bd0038023b00b715551b9619cd1c2401850c2f0f88018833,0xcc02580dfe0f88018835,0x242023f0236001a023d00c2114315a00ba30f0010370c9606a4008e23,0x252025a09b706a4008e25,0x2570021025b007f0240023f0df90f00105b1680199315a00870000a3b,0x1e025c1e000870000a3c,0x242025c11430870000a3d,0x25b007f00b6003002420025105b168013af14a4114307800b34000e33]
private def page308 : Pages := .branch page306 page307
private def page309 : Pages := .page #[0x3b014f0b480962008604,0x14014f00000962008605,0x13b00e809610b8d14ef0002668022,0x13b001a09610f00059e0002630022,0xe8001a014b014d013b013a0b8d0f000f9d12ee09610334097400880b,0xc201540c96097400880c,0x301540000097400880d,0x1470146015200d0013d01530f97163a14ef1b960d2f059e0bfa018223,0x1420157014d0bfa018225,0x145001e014e00070140013f184b1e001aaf1e000d37049c0a8c008a13,0x2101590f000a8c008a14,0x108015902d30a8c008a15,0x15200d000bd0038014200b714ef1b9619cd1c24014d0c2f0f58018833,0xcc015c0dfe0f58018835,0x15b00210080007f014501440d5f0f000eff1680184b166807c8000a3b,0x1e015e1e0007c8000a3c]
private def page310 : Pages := .page #[0x543054e06870828000835,0x5390538054d05450511051019f31aac1a9b1b1203530d2d10ec018833,0x53a055103b010ec018834,0x51e05510d8010ec018835,0x515007f053d05370513001a156916800b5f0bac12e10f00047a000e23,0x55005540eaf047a000e25,0x55505170550001a05150537132914fc0eaf0f0015690bac0a34008e23,0x53d05560b5f0a34008e25,0x54200210557007f051805170ea30f00159316801be514fc090e000a3b,0x1e05581e00090e000a3c,0x55505581329090e000a3d,0x51d002f1dad1e0000520002c80042,0x51d002d1dad00001dad0002c58042,0x2f055b1e0000521e520002420042,0x55c002d1dad00001dad0002668042,0x2d055b0543054f055c035600000052068706d81dad142a09da009033]
private def page311 : Pages := .branch page309 page310
private def page312 : Pages := .page #[0x108034e02d30b5a008a15,0x35000210349007f034d03460e2d0f0010d316801a1d156008a2000a3b,0x1e03511e0008a2000a3c,0x34b0351117d08a2000a3d,0x34b035202fe001a034900c2117d155e0ba90f0010d30c96070c008e23,0x314035409cb070c008e25,0x142a010031,0x3560025142a07801baa0002420032,0xb60356030f003b00ba00de13af142a09cb0b48061d020e0606000c1b,0x25035807800606000c1c,0xba00250010035900b6003b061d07800000017a13af0b48095c008c1b,0x356035a142a095c008c1c,0xcc00b7003d004300bd00d80dfe0c2f0b48081d19cd0c3c0fe8010c1b,0x357035c1baa0fe8010c1c,0x31400c200b6035602fe002509cb0c9613af142a0ba907800606000833,0xba035e061d0606000835]
private def page313 : Pages := .branch page311 page312
private def page314 : Pages := .branch page308 page313
private def page315 : Pages := .page #[0x4b9002104cf007f048e048d0e870f00154116801b5b152408f6000a3b,0x1e04d01e0008f6000a3c,0x4cd04d012b308f6000a3d,0x496002f1d4f1e0000b00002c80042,0x2f04d31e0000b01eb00002420042,0x494002d1d6d00001d6d0002668042,0x4c003560494002f04bd04d313c9142a1d6d1e00067100b0064a000c43,0x4c504d606f4064a000c44,0x2d04d704bd04c504940356000000aa067106f41d6d142a09c6009033,0x4c004d813c909c6009035,0x4c304ba04d504d4049704961a791b2c1d6d1eb00dae1d4f106c018c43,0x4ca04da0d1d106c018c44,0x5a04da1e00106c018c45,0x4aa049f0074068a06fe0002420002,0x1404a8000005c505c50002668002,0x14049f0000068a068a0002630002]
private def page316 : Pages := .branch page149 page315
private def page317 : Pages := .page #[0x2102cf0f000b4c008a14,0x10802cf02d30b4c008a15,0x2cb00d000bd003802b800b7156d1b9619cd1c2401910c2f0f92018833,0xcc02d20dfe0f92018835,0x2bf02bc0295001a02ba00c2116d15720ba70f0010a70c9606ee008e23,0x2b102d409c506ee008e25,0x2d1002102d5007f02bd02bc0e1f0f0010b3168019f515720896000a3b,0x1e02d61e000896000a3c,0x2bf02d6116d0896000a3d,0x2d5007f00b6003002bf002510b3168013af14a4116d07800b54000e33,0xba02d9061d0b54000e35,0x2b002c602d0129a156a000242000a,0x302c60000129a129a000263000a,0x302b0001402c902a602c4000002d0000001820fb706f40ba8000203,0x2c602dd129a0ba8000204,0x10802d0000302b002c702c602d303b4000002d01b1d129a0b6800040b]
private def page318 : Pages := .branch page316 page317
private def page319 : Pages := .page #[0x1b301b709970b9b15330002668022,0x1b3001a09970f0005680002630022,0x1b7001a01c901cb01b301b20b9b0f000fad12c8099702fe099c00880b,0xc201d20c96099c00880c,0x301d20000099c00880d,0x1c501c401d000d001b501d10fab15ca15331b960d7705680c0e018223,0x1bc01d501750c0e018225,0x1d400c201cf003b01b700de099b0c9609990b480b9b020e0b9e00081b,0x1001d700000b9e00081d,0x1c1001e01cc000701ba01b918e71e001ae51e000d95043e0adc008a13,0x2101d90f000adc008a14,0x10801d902d30adc008a15,0x1d000d000bd003801bc00b715331b9619cd1c2401750c2f0f78018833,0xcc01dc0dfe0f78018835,0x1c301c001d8001a01be00c210f515fa0b9d0f000f850c96060a008e23,0x1d401de099b060a008e25]
private def page320 : Pages := .page #[0x2d05ce000006b6000c45,0x5d005c706b506ae000036]
private def page321 : Pages := .branch page319 page320
private def page322 : Pages := .page #[0x3ca002503cf001a00b6039d064507800db30f0013af0bfe083a008c23,0x35603d0142a083a008c24,0x3bd03bc03cd0357039f00b717a71afe1a1f1baa023d0c2f107a018833,0x3c703d20df0107a018835,0x3a603a303cf001a03a103d111e115460db30f00133b0bf0094c008e23,0x3c103d40abf094c008e25,0x3c6002103d5007f03a403a30e4b0f00140b16801a7f154608c0000a3b,0x1e03d61e0008c0000a3c,0x3a603d611e108c0000a3d,0x3d5007f00b6035603a60025140b168013af142a11e107800ba8000e33,0x3ca03d906450ba8000e35,0x3cd035700c800c703c703a81a1f1baa1d0b1f620df01c3d101e018c43,0xb703db0c2f101e018c44,0x5a03db1e00101e018c45,0x3b703b000dc06b407900002420002,0x1403b0000006b406b40002630002]
private def page323 : Pages := .branch page321 page322
private def page324 : Pages := .branch page318 page323
private def page325 : Pages := .branch page314 page324
private def page326 : Pages := .branch page304 page325
private def page327 : Pages := .page #[0x408042f02c30de4018225,0x40d001e0421000703fa03f91ab51e001ca11e000e55037e0b88008a13,0x2104310f000b88008a14,0x108043102d30b88008a15,0x3560402142a074c1b760002420032,0x35603fd142a065b0dce0002478032,0xb603560425035b03fd03fc13af142a0a050ace065b01240666000c1b,0x4020436074c0666000c1c,0x10043600000666000c1d,0x43804020010043700b6035b0665074c000000e613af0ace0984008c1b,0x3560439142a0984008c1c,0x435040703690427040003ff0dce0c650ace09271a310b6a104e010c1b,0x434043b1b76104e010c1c,0x422043b09ff104e010c1d,0x42e040500b60356040304020b210bda13af142a0e0f074c07e4000833,0x1a043e0f0007e4000834]
private def page328 : Pages := .branch page34 page327
private def page329 : Pages := .page #[0x216001a02070229021202110ba10f000fb112b009ab02ea09b200880b,0xc202300c9609b200880c,0x30230000009b200880d,0x2240223022e00d00214022f0fb115a0154d1b960d8b05540c14018223,0x21b023301810c14018225,0x23200c2022d003b021600de09b10c9609ad0b480ba1020e0ba400081b,0x10023500000ba400081d,0x220001e022a000702190218196b1e001b011e000dd703fc0b16008a13,0x2102370f000b16008a14,0x108023702d30b16008a15,0x22e00d000bd0038021b00b7154d1b9619cd1c2401810c2f0f84018833,0xcc023a0dfe0f84018835,0x222021f0236001a021d00c2113315b40ba30f0010110c960686008e23,0x232023c09b10686008e25,0x2390021023d007f0220021f0de90f0010371680196b15b40860000a3b,0x1e023e1e000860000a3c]
private def page330 : Pages := .branch page328 page329
private def page331 : Pages := .page #[0x3011f00000f8d0f8d000266800a,0x30121000013281328000263000a,0x301260014003f011f000d00000350000001ec0f8d07800b88000203,0x470132040f0b88000205,0x1080129000301260122012102d304d6000003501a6513280afa00040b,0x701341e000afa00040c,0x13301340f970afa00040d,0x12700e809450b8d14d30002668022,0x127001a09450f0005ba0002630022,0xe8001a01330135012701260b8d0f000f97130609450350096200880b,0xc201390c96096200880c,0x301390000096200880d,0x130012f013700d0010701380f8d167814d31b960d1905ba0bf0018223,0x12c013c013f0bf0018225,0x12e001e01360007012a012918011e001a911e000cfd04d60a64008a13,0x21013e0f000a64008a14]
private def page332 : Pages := .page #[0x10052b052f052604ef04ee0000007805fb067c0a11005c0a16008603,0x50505300a640a16008604,0x14053000000a16008605,0x520051f052c050804f204f105e906e00a110a9e05c709ab104a01801b,0x52105330684104a01801c,0x52d05330a64104a01801d,0x51104f803530b4f0ea30002ec8022,0x511001a03530f000bac0002e10022,0x537001a0bac0f001aac0002420022,0x4f805360b4f0ea319f30002668022,0x4f8001a0b4f0f0003b00002630022,0x536001a0527052904f804f70ea30f0011e512740b4f00720b6000880b,0x537053b0bac0b6000880c,0x3053b00000b6000880d,0x52305220539053804fa053a11c112ea19f31aac116703b00e6c018223,0x511053e03530e6c018225]
private def page333 : Pages := .branch page331 page332
private def page334 : Pages := .page #[0x314032f09cb0704008e25,0x32c00210330007f0320031f0e290f0010cf16801a151564089e000a3b,0x1e03311e00089e000a3c,0x30703311179089e000a3d,0x330007f00b600300307002510cf168013af14a4117907800b5e000e33,0xba0334061d0b5e000e35,0x313032302ca1294155e000242000a,0x30323000012941294000263000a,0x303130014030e02f3030c000002ca0000017c0fb906ec0baa000203,0x323033812940baa000204,0x3090336032600d0032903270fb9155e15751b960db105340c1c018223,0x32e033a01970c1c018225,0x335033202fe001a033000c2117b15620ba90f0010cf0c960706008e23,0x314033c09cb0706008e25,0x32c0021033d007f033303320e290f0010d116801a171562089e000a3b,0x335033e117b089e000a3d]
private def page335 : Pages := .branch page333 page334
private def page336 : Pages := .branch page330 page335
private def page337 : Pages := .page #[0x47004820b390e6919a30002668022,0x470001a0b390f0003c60002630022,0x482001a04a004a20470046f0e690f00117d12800b3900960b4600880b,0x48404b20bc80b4600880c,0x304b200000b4600880d,0x49c049b04b004af047204b1112b131a19a31ac810e703c60df8018223,0x48704b503190df8018225,0x48e001e04a30007047504741b5b1e001cfd1e000e6b03680bb4008a13,0x2104b70f000bb4008a14,0x10804b702d30bb4008a15,0x3560481142a07021b2c0002420032,0x47c035604ab047b0479047813b1142a0a0d0a82066b00b00672000c1b,0x48104bb07020672000c1c,0x1004bb00000672000c1d,0x4bd0481001004bc047c047b067107020000009013b10a8209bc008c1b,0x35604be142a09bc008c1c]
private def page338 : Pages := .branch page168 page337
private def page339 : Pages := .page #[0xc202af0c9609c600880c,0x302af000009c600880d,0x28302a202ad00d0029302ae0fb5157415691b960da3053e0c18018223,0x29a02b2018d0c18018225,0x29f001e02a900070298029719e31e001b1b1e000e0f03c40b44008a13,0x2102b40f000b44008a14,0x10802b402d30b44008a15,0x2ad00d000bd0038029a00b715691b9619cd1c24018d0c2f0f90018833,0xcc02b70dfe0f90018835,0x2a1029e0295001a029c00c21167157a0ba70f0010950c9606e2008e23,0x2b102b909c506e2008e25,0x2b6002102ba007f029f029e0e170f0010a7168019e3157a088e000a3b,0x1e02bb1e00088e000a3c,0x2a102bb1167088e000a3d,0x2ba007f00b6003002a1002510a7168013af14a4116707800b50000e33,0xba02be061d0b50000e35]
private def page340 : Pages := .branch page338 page339
private def page341 : Pages := .page #[0x192001a098f0f0005700002630022,0x196001a01a801aa019201910b990f000fab12cc098f0306099800880b,0xc201b10c96099800880c,0x301b10000099800880d,0x1a401a301af00d0019401b00fa715d815291b960d6905700c0a018223,0x19b01b4016d0c0a018225,0x1b300c201ae003b019600de09970c9609930b480b99020e0b9c00081b,0x1001b600000b9c00081d,0x1a0001e01ab00070199019818b11e001adf1e000d89044a0ac2008a13,0x2101b80f000ac2008a14,0x10801b802d30ac2008a15,0x1af00d000bd0038019b00b715291b9619cd1c24016d0c2f0f74018833,0xcc01bb0dfe0f74018835,0x1a2019f01b7001a019d00c210e116080b9b0f000f590c9605ee008e23,0x1b301bd099705ee008e25,0x1ba002101be007f01a0019f0d950f000f85168018b116080806000a3b]
private def page342 : Pages := .page #[0x5ad05ae12070b9400040d,0x57a059409d90a6c00480004d0001a,0x14057705780591057505b1000000420a190a4c06090048062600001b,0x1005b20000062600001d,0x1005b105b305ac0578057700000048062506720a1900420a1c008603,0x59105b40a4c0a1c008604,0x1405b400000a1c008605,0x59d0583037b0b6d0ee90002ec8022,0x59d001a037b0f000b840002e10022,0x30582058305b805ad001a000000260b6d0b8412070f000358000223,0x5b705b90ee90358000225,0x5b7001a05ba05af058305820ee90f001241126c0b6d00260b7800880b,0x5b805bb0b840b7800880c,0x305bb00000b7800880d,0x5a905950d6c1aa7069d0004f48032,0x59c05950d4f1aa713fb0004d58032]
private def page343 : Pages := .branch page341 page342
private def page344 : Pages := .page #[0x32303af12940be0000204,0x36b03af05330be0000205,0x10803920003038f0385032302d3038e000001ae1c7312940b7400040b,0x703b21e000b7400040c,0x3b103b211130b7400040d,0x388001009e9000009e9000266801a,0x100395036b03b00388038700000146053306b409e900e409f2008603,0x35b03b60ace09f2008604,0x1403b6000009f2008605,0x38003aa03b50398038b038a053307a409e90b8a04db08bf0fba01801b,0x3ab03b906c00fba01801c,0x36903b90ace0fba01801d,0x39d001a0bfe0f001afe0002420022,0x390039b0a6d0d3917a70002668022,0x390001a0a6d0f0004920002630022,0x39b001a03b103b30390038f0d390f001113128c0a6d01ae0ac000880b]
private def page345 : Pages := .branch page343 page344
private def page346 : Pages := .branch page340 page345
private def page347 : Pages := .branch page336 page346
private def page348 : Pages := .page #[0x3046e00000b3a00880d,0x4590458046c046b0430046d1127133e196b1ad010a703de0dee018223,0x445047102f90dee018225,0x44c001e04600007043304321ae91e001ca71e000e5b03780b98008a13,0x2104730f000b98008a14,0x108047302d30b98008a15,0x356043f142a071c1b460002420032,0xb603560467043a0438043713af142a0a090aa6066500e6066c000c1b,0x43f0477071c066c000c1c,0x1004770000066c000c1d,0x479043f0010047800b6043a066b071c000000b013af0aa609a8008c1b,0x356047a142a09a8008c1c,0x467047a0a0909a8008c1d,0x455044404620469043d043c0dc20cc10aa609491a4d0b28105c010c1b,0x476047d1b46105c010c1c,0x461047d0a05105c010c1d]
private def page349 : Pages := .branch page39 page348
private def page350 : Pages := .page #[0xc2026f0c9609bc00880c,0x3026f000009bc00880d,0x2620261026d00d00254026e0fb31588155b1b960d9905480c16018223,0x259027201890c16018225,0x27100c2026c003b023600de09bb0c9609b90b480ba3020e0ba600081b,0x10027400000ba600081d,0x25e001e026900070257025619b31e001b111e000df903da0b32008a13,0x2102760f000b32008a14,0x108027602d30b32008a15,0x26d00d000bd0038025900b7155b1b9619cd1c2401890c2f0f8a018833,0xcc02790dfe0f8a018835,0x260025d0275001a025b00c2115115900ba50f00105b0c9606be008e23,0x271027b09bb06be008e25,0x2780021027c007f025e025d0e050f001079168019b31590087c000a3b,0x1e027d1e00087c000a3c,0x260027d1151087c000a3d]
private def page351 : Pages := .branch page349 page350
private def page352 : Pages := .page #[0xc2016f0c96098200880c,0x3016f0000098200880d,0x1620161016d00d00158016e0f9d161015011b960d47058c0c00018223,0x15d017201590c00018225,0x17100c2016c003b00e800de09810c9609790b480b8d020e0b9600081b,0x10017400000b9600081d,0x160001e01690007015b015a187b1e001ac51e000d5f04740aa6008a13,0x2101760f000aa6008a14,0x108017602d30aa6008a15,0x16d00d000bd0038015d00b715011b9619cd1c2401590c2f0f62018833,0xcc01790dfe0f62018835,0xc6015f0175001a008000c210b316380b950f000eff0c96058c008e23,0x171017b0981058c008e25,0x1780021017c007f0160015f0d790f000f0d1680187b163807e6000a3b,0x1e017d1e0007e6000a3c,0xc6017d10b307e6000a3d]
private def page353 : Pages := .page #[0x56d056e11f90b9000040d,0x534054c09c50a8800600004d0001a,0x53200100a1500000a15000266801a,0x54900100a5c00000a5c000247801a,0x14053105320549052f05710000004e0a150a5c05fb0060060a00001b,0x1005740000060a00001d,0x1005710575056c0532053100000060060906760a15004e0a1a008603,0x54905760a5c0a1a008604,0x14057600000a1a008605,0x56605650572054c0535053405fb06ca0a150a8805e509c5105601801b,0x5670579067c105601801c,0x57305790a5c105601801d,0x553053d036b0b5f0ecb0002ec8022,0x553001a036b0f000b940002e10022,0x57d001a0b940f001a940002420022,0x53d057c0b5f0ecb1a2b0002668022]
private def page354 : Pages := .branch page352 page353
private def page355 : Pages := .page #[0x361001a0c1c0f001b1c0002420022,0x314035f09cb0c2315ef0002668022,0x35f001a02f30323031403130c230f000fb9129409cb02ca0a1e00880b,0x36103720c1c0a1e00880c,0x3037200000a1e00880d,0xcc00b70369036800bd035d0dfe0c2f0ace085119cd0bc20ffa010c1b,0x35703751baa0ffa010c1c,0x374036100b60356035f00250a1d0c1c13af142a0c230780068c000833,0xba0377061d068c000835,0x371037000bd0357036300b715ef1b1c19cd1baa01c90c2f0ff6018833,0xcc03790dfe0ff6018835,0x36703520378001a0365036111c5155e0ca90f0011730c1c0840008e23,0x374037b0a1d0840008e25,0x3500021037c007f035303520e2d0f00125d16801a1f155e08a2000a3b,0x367037d11c508a2000a3d,0x36d0339010206ea07ec0002420002]
private def page356 : Pages := .branch page354 page355
private def page357 : Pages := .branch page351 page356
private def page358 : Pages := .page #[0x4de04dd04e904c204ae04ad05c506fe0a0d0abc058f0983103601801b,0x4df04f0068a103601801c,0x4ea04f00a6e103601801d,0x4c8001a0bc20f001ac20002420022,0x4b404c60b450e7d19c30002668022,0x4b4001a0b450f0003ba0002630022,0x4c6001a04e504e704b404b30e7d0f0011c112780b4500820b5000880b,0x4c804f60bc20b5000880c,0x304f600000b5000880d,0x4e104e004f404f304b604f5117d130219c31ac2111103ba0e32018223,0x4cb04f903350e32018225,0x4d2001e04e8000704b904b81ba91e001d491e000e87034c0bc4008a13,0x2104fb0f000bc4008a14,0x10804fb02d30bc4008a15,0x4dc04c30d941a7906730004f48032,0x4ca04c30d1d1a7913cb0004d58032]
private def page359 : Pages := .branch page186 page358
private def page360 : Pages := .page #[0xba02ef061d0b58000e35,0x302e3001402c902a602de000002ce000001820fb706f20baa000203,0x2e002f112980baa000204,0x4702f1040f0baa000205,0x10802e8000302e302e102e002d303b0000002ce1b1f12980b6a00040b,0x702f41e000b6a00040c,0x2f302f40fb90b6a00040d,0x1000de004702f202ca02c90000020e040f06ee09c5018209ca008603,0x3b02f70b4809ca008604,0x1402f7000009ca008605,0x295001a02f302f502e402e30ba70f000fb9129609c702ce09ca00880b,0xc202fa0c9609ca00880c,0x302fa000009ca00880d,0x2fc00c202f9003b029500de09c90c9609c90b480ba7020e0baa00081b,0x1002fd00000baa00081d,0x2ee001e02f6000702e902e81a0b1e001b231e000e2303b00b52008a13]
private def page361 : Pages := .branch page359 page360
private def page362 : Pages := .page #[0x1d401d8099b0b9d15390002668022,0x1d4001a099b0f0005640002630022,0x1d8001a01c901eb01d401d30b9d0f000fad12be099b02fa09a600880b,0xc201f20c9609a600880c,0x301f2000009a600880d,0x1e601e501f000d001d601f10fad15c215391b960d8305640c10018223,0x1dd01f501790c10018225,0x1e2001e01ec000701db01da19171e001aef1e000daf04240af2008a13,0x2101f70f000af2008a14,0x10801f702d30af2008a15,0x1f000d000bd003801dd00b715391b9619cd1c2401790c2f0f7a018833,0xcc01fa0dfe0f7a018835,0x1e401e101d8001a01df00c2110515de0b9d0f000fa50c96063a008e23,0x1f401fc09a5063a008e25,0x1f9002101fd007f01e201e10dc50f000fdf1680191715de083a000a3b,0x1e01fe1e00083a000a3c]
private def page363 : Pages := .page #[0x3d1001a0bf00f001af00002420022,0x3c103cf0abf0db318730002668022,0x3c1001a0abf0f0004400002630022,0x3cf001a03e503e703c103c00db30f001121128a0abf013e0afa00880b,0x3d103f30bf00afa00880c,0x303f300000afa00880d,0x3e103e003f103f003c303f2111313ca18731af00ff504400dca018223,0x3d303f602890dca018225,0x3d8001e03e8000703c603c51aa11e001c971e000e4b03880b82008a13,0x2103f80f000b82008a14,0x10803f802d30b82008a15,0xb6035603ec035b03ca03c913af142a09ff0ace0645013a065c000c1b,0x2503fb0780065c000c1c,0x1003fb0000065c000c1d,0x3dd00b7036903ee03cd03cc0de20c2f0ace090d1a1f0b741040010c1b,0x35703fe1baa1040010c1c]
private def page364 : Pages := .branch page362 page363
private def page365 : Pages := .branch page361 page364
private def page366 : Pages := .branch page357 page365
private def page367 : Pages := .branch page347 page366
private def page368 : Pages := .branch page326 page367
private def page369 : Pages := .branch page283 page368
private def data3 : Reader 9 := page369.read (by decide)
private def assumptions3 : List (Fact 9) := [(.bound 3 (.pos .diff) (-1039)),(.bound 6 (.neg .y) (-2520)),(.bound 2 (.neg .y) (-362)),(.bound 6 (.pos .y) 2581)]
private theorem part3_0 : Segment initial assumptions3 data3 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part3_48 : Segment initial assumptions3 data3 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part3_96 : Segment initial assumptions3 data3 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part3_144 : Segment initial assumptions3 data3 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part3_192 : Segment initial assumptions3 data3 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part3_240 : Segment initial assumptions3 data3 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part3_288 : Segment initial assumptions3 data3 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part3_336 : Segment initial assumptions3 data3 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part3_384 : Segment initial assumptions3 data3 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part3_432 : Segment initial assumptions3 data3 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part3_480 : Segment initial assumptions3 data3 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part3_528 : Segment initial assumptions3 data3 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part3_576 : Segment initial assumptions3 data3 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part3_624 : Segment initial assumptions3 data3 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part3_672 : Segment initial assumptions3 data3 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part3_720 : Segment initial assumptions3 data3 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part3_768 : Segment initial assumptions3 data3 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part3_816 : Segment initial assumptions3 data3 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part3_864 : Segment initial assumptions3 data3 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part3_912 : Segment initial assumptions3 data3 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part3_960 : Segment initial assumptions3 data3 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part3_1008 : Segment initial assumptions3 data3 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem part3_1056 : Segment initial assumptions3 data3 1056 1104 := segment_of_test 1056 48 (by decide +kernel)
private theorem part3_1104 : Segment initial assumptions3 data3 1104 1152 := segment_of_test 1104 48 (by decide +kernel)
private theorem part3_1152 : Segment initial assumptions3 data3 1152 1200 := segment_of_test 1152 48 (by decide +kernel)
private theorem part3_1200 : Segment initial assumptions3 data3 1200 1248 := segment_of_test 1200 48 (by decide +kernel)
private theorem part3_1248 : Segment initial assumptions3 data3 1248 1296 := segment_of_test 1248 48 (by decide +kernel)
private theorem part3_1296 : Segment initial assumptions3 data3 1296 1344 := segment_of_test 1296 48 (by decide +kernel)
private theorem part3_1344 : Segment initial assumptions3 data3 1344 1392 := segment_of_test 1344 48 (by decide +kernel)
private theorem part3_1392 : Segment initial assumptions3 data3 1392 1440 := segment_of_test 1392 48 (by decide +kernel)
private theorem part3_1440 : Segment initial assumptions3 data3 1440 1488 := segment_of_test 1440 48 (by decide +kernel)
private theorem part3_1488 : Segment initial assumptions3 data3 1488 1490 := segment_of_test 1488 2 (by decide +kernel)
private theorem leaf3 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 3) (.pos .diff) (-1039)) (hr2 : Upper (p 6) (.neg .y) (-2520)) (hr3 : Upper (p 2) (.neg .y) (-362)) (hl4 : Upper (p 6) (.pos .y) 2581) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions3) (read:=data3) (last:=1489) hs hd ?_ (append_segment (append_segment (append_segment (append_segment (append_segment part3_0 part3_48) (append_segment part3_96 part3_144)) (append_segment (append_segment part3_192 part3_240) (append_segment part3_288 part3_336))) (append_segment (append_segment (append_segment part3_384 part3_432) (append_segment part3_480 part3_528)) (append_segment (append_segment part3_576 part3_624) (append_segment part3_672 part3_720)))) (append_segment (append_segment (append_segment (append_segment part3_768 part3_816) (append_segment part3_864 part3_912)) (append_segment (append_segment part3_960 part3_1008) (append_segment part3_1056 part3_1104))) (append_segment (append_segment (append_segment part3_1152 part3_1200) (append_segment part3_1248 part3_1296)) (append_segment (append_segment part3_1344 part3_1392) (append_segment part3_1440 part3_1488))))) (by decide +kernel)
  unfold assumptions3
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> assumption
private def page370 : Pages := .page #[0x3ef03ee03fb038b03df03fc0ff513b0181b1ad40f83045e0d02018223,0x3e8040002cd0d02018225,0x3ed001e03f6000703e203e11b9b1e001b851e000e8b03480bbc008a13,0x2104020f000bbc008a14,0x108040202d30bbc008a15,0x3ff03700356003003e600250ae70bd4142b14a40d7907800700000833,0x35f040506dd0700000835,0x3fb038b0369003803e80358181b1ad41b091c2402cd0cab1078018833,0x37e04070d6e1078018835,0x3c703ec0406001a03ea037012a115060ddd0f0013df0bd409a0008e23,0x3ff04090ae709a0008e25,0x4040021040a007f03ed03ec0e8f0f00148716801b9b150608fe000a3b,0x1e040b1e0008fe000a3c,0x3c7040b12a108fe000a3d,0x3fe03f500ec12761362000242000a,0x303f300000ffb0ffb000266800a]
private def page371 : Pages := .branch page0 page370
private def page372 : Pages := .branch page371 page201
private def page373 : Pages := .branch page203 page206
private def page374 : Pages := .branch page372 page373
private def page375 : Pages := .page #[0x2d047e047f0473047a045d0000005e06ed074c1d9f14960984009033,0x2f04801e000984009034,0x475048014350984009035,0x3690471047c047b046104601b091c041d9f1e600d6c1d9f10a0018c43,0x47704830d2f10a0018c44,0x5a04831e0010a0018c45,0x108046f0003046c0463044102d3032e0000003c1cbf12740b9000040b,0x704861e000b9000040c,0x46a0486119f0b9000040d,0x478046d036b0b650ed10002ec8022,0x478001a036b0f000b940002e10022,0x48a001a0b940f001a940002420022,0x46d04890b650ed11a370002668022,0x46d001a0b650f00039a0002630022,0x3046c046d048a046a001a0000003c0b650b94119f0f000320000223,0x489048e0ed10320000225]
private def page376 : Pages := .branch page3 page375
private def page377 : Pages := .branch page376 page211
private def page378 : Pages := .page #[0x303640014030e02f30339000002b80000017c0fb906ea0bae000203,0x323038012940bae000204,0x470380040f0bae000205,0x108034f000303640324032302d303a6000002b81b2512940b6c00040b,0x38203830fbd0b6c00040d,0x43036c081d0c2802040004d0001a,0x10038500470381030f030e00000204040f06e609cb017c09d0008603,0x3b03860b4809d0008604,0x140386000009d0008605,0x4c03400325036c00e00043040f086609cb0c280391081d0ee601801b,0x3d03890b480ee601801d,0x370001a0bd40f001ad40002420022,0x314036e09cb0bfb15c70002668022,0x36e001a03820323031403640bfb0f000fbd129409cb02b80a0400880b,0x370038d0bd40a0400880c,0x3038d00000a0400880d]
private def page379 : Pages := .branch page213 page378
private def page380 : Pages := .branch page377 page379
private def page381 : Pages := .branch page374 page380
private def page382 : Pages := .page #[0x10804320003042f042603f502d3033e0000008c1b9b12760b8c00040b,0x704401e000b8c00040c,0x42d044010750b8c00040d,0x4380430034d0b3f0e8d0002ec8022,0x438001a034d0f000bb20002e10022,0x444001a0bb20f001ab20002420022,0x43004430b3f0e8d19cd0002668022,0x430001a0b3f0f0003c00002630022,0x3042f04300444042d001a0000008c0b3f0bb210750f0002a6000223,0x44304480e8d02a6000225,0x443001a044904410430042f0e8d0f00113312740b3f008c0b5800880b,0x444044a0bb20b5800880c,0x3044a00000b5800880d,0x44c044403560030044300250b570bb2142b14a40e8d07800792000833,0x1a044d0f000792000834,0x4460445036900380438043719cd1ab21b091c24034d0cd710cc018833]
private def page383 : Pages := .branch page5 page382
private def page384 : Pages := .branch page383 page222
private def page385 : Pages := .branch page224 page227
private def page386 : Pages := .branch page384 page385
private def page387 : Pages := .branch page72 page232
private def page388 : Pages := .page #[0x37e03bf0d6e0ff8018835,0x3a1039e03be001a039c0370129115580cf10f0012010bd40890008e23,0x3b703c10a4d0890008e25,0x3bc002103c2007f039f039e0e710f0012dd16801b07155808e2000a3b,0x1e03c31e0008e2000a3c,0x3a103c3129108e2000a3d,0x3c2007f0356003003a1002512dd1680142b14a4129107800bc4000e33,0x35f03c606dd0bc4000e35,0x3af03a7015a06b808120002420002,0x1403a7000006b806b80002630002,0x3b603aa018612921418000242000a,0x303a800000feb0feb000266800a,0x303aa000012921292000263000a,0x303b6001403af03a803a7000001860000015a0feb06b80be6000203,0x3aa03cd12920be6000204,0x4703cd040f0be6000205]
private def page389 : Pages := .branch page234 page388
private def page390 : Pages := .branch page387 page389
private def page391 : Pages := .branch page386 page390
private def page392 : Pages := .branch page381 page391
private def page393 : Pages := .page #[0x417038b036900380408035818d91ad41b091c2403090cab10a2018833,0x37e04200d6e10a2018835,0x3c7040c041f001a040a037012a115020e230f0014870bd409d4008e23,0x41b04220b1b09d4008e25,0x41d00031011000010110002ec800a,0x10804030003041a041503f502d30344000000b81b8712760b8a00040b,0x424042510110b8a00040d,0x421041b03330b1b0e4f0002ec8022,0x421001a03330f000bcc0002e10022,0x428001a0bcc0f001acc0002420022,0x41b04270b1b0e4f196b0002668022,0x41b001a0b1b0f0003e40002630022,0x3041a041b04280424001a000000b80b1b0bcc10110f000226000223,0x427042c0e4f0226000225,0x427001a042d03f5041b041a0e4f0f00107512760b1b00b80b4000880b,0x428042e0bcc0b4000880c]
private def page394 : Pages := .branch page11 page393
private def page395 : Pages := .branch page394 page244
private def page396 : Pages := .branch page246 page249
private def page397 : Pages := .branch page395 page396
private def page398 : Pages := .page #[0x4980481049d002f047f049c144d147c1dcf1e0006ed0030070e000c43,0x49604a00722070e000c44,0x2d04a00000070e000c45,0x5a04840485049a049f04931e001dcf0d600d471dcf1bc802d0011033,0x49e04a31e3002d0011034,0x49404a31b2302d0011035,0x49a04a40d471b60070c0004d00032,0x4a204a6070d070c000036]
private def page399 : Pages := .branch page14 page398
private def page400 : Pages := .branch page399 page254
private def page401 : Pages := .page #[0x39c007f035600300378002512011680142b14a4125f07800bb4000e33,0x35f03a006dd0bb4000e35,0x3870381017806e6085e0002420002,0x140381000006e606e60002630002,0x38e032301d012941464000242000a,0x3038200000fbd0fbd000266800a,0x3038e0014038703820381000001d0000001780fbd06e60bdc000203,0x32303a612940bdc000204,0x4703a6040f0bdc000205,0x10803930003038e0384032302d303a0000001d01b2912940b6e00040b,0x703a91e000b6e00040c,0x3a803a90feb0b6e00040d,0x430396081d0c0a01f60004d0001a,0x388001009cf000009cf000266801a,0x1003ac004703a703880387000001f6040f06b809cf017809ee008603,0x3b03ae0b4809ee008604]
private def page402 : Pages := .branch page256 page401
private def page403 : Pages := .branch page400 page402
private def page404 : Pages := .branch page397 page403
private def page405 : Pages := .page #[0x450045f0d0b1094018c44,0x5a045f1e001094018c45,0x10804320003044b0442044102d3033e0000005a1c0112740b8c00040b,0x449046211330b8c00040d,0x451044c035d0b570eb50002ec8022,0x451001a035d0f000ba20002e10022,0x465001a0ba20f001aa20002420022,0x44c04640b570eb51a0d0002668022,0x44c001a0b570f0003a80002630022,0x3044b044c04650449001a0000005a0b570ba211330f0002ea000223,0x46404690eb502ea000225,0x464001a046a0441044c044b0eb50f00119f12740b57005a0b6600880b,0x465046b0ba20b6600880c,0x3046b00000b6600880d,0x457001e04630007043304321bf51e001cbf1e000e95033e0bd2008a13,0x21046e0f000bd2008a14]
private def page406 : Pages := .branch page16 page405
private def page407 : Pages := .branch page406 page265
private def page408 : Pages := .page #[0x2d035e035f002500bc0030000000a206dd07801d0b14a4095c009033,0x3560360142b095c009035,0x35a001a0c840f001b840002420022,0x2fe001a02f30323031403130ba90f000fb9129409cb02ca09cc00880b,0x35a03630c8409cc00880c,0x309033603260362033b03270fb9155e15751b840db305340c2e018223,0x32e036501970c2e018225,0x314035a030f003b02fe00de09cb0c8409cb0b480ba9020e0bae00081b,0x10036700000bae00081d,0x356035f142b06dd1b090002668032,0x30035f14a406dd0dc60002478032,0x36a0358003d0043036900d80dc60cab0b48081d1b090c3c0ffc010c1b,0x38036b1c240ffc010c1c,0x314035a035600300368002509cb0c84142b14a40bad0780051e000833,0x35f036d06dd051e000835,0x35f0025036e001a0356035a06dd07800bfb0f00142b0c8408d0008c23]
private def page409 : Pages := .branch page267 page408
private def page410 : Pages := .branch page407 page409
private def page411 : Pages := .branch page110 page275
private def page412 : Pages := .page #[0x3c5001e03d2000703bc03bb1b731e001b771e000e7103620bb8008a13,0x2103e00f000bb8008a14,0x10803e002d30bb8008a15,0x37e0358003d03d8036903960d6e0cab0b48083d1b090c0a1024010c1b,0x3803e31c241024010c1c,0x3dd03700356003003be00250aa10bd4142b14a40cf10780069c000833,0x35f03e506dd069c000835,0x3d9038b0369003803c00358173f1ad41b091c2402890cab103c018833,0x37e03e70d6e103c018835,0x3c703c403e6001a03c2037012a1151e0d790f0012dd0bd4093e008e23,0x3dd03e90aa1093e008e25,0x3e2002103ea007f03c503c40e8b0f0013df16801b73151e08fa000a3b,0x1e03eb1e0008fa000a3c,0x3c703eb12a108fa000a3d,0x3dc03d10132127e13b0000242000a,0x303cf00000ff50ff5000266800a]
private def page413 : Pages := .branch page277 page412
private def page414 : Pages := .branch page411 page413
private def page415 : Pages := .branch page410 page414
private def page416 : Pages := .branch page404 page415
private def page417 : Pages := .branch page392 page416
private def page418 : Pages := .page #[0x303f5000012761276000263000a,0x303fe001403f903f303f2000000ec000001400ffb06920bee000203,0x3f5041112760bee000204,0x470411040f0bee000205,0x1080403000303fe03f603f502d30344000000ec1b8512760b8a00040b,0x41304140ffd0b8a00040d,0x40803ff03090ae70df10002ec8022,0x3ff04160ae70df118d90002668022,0x3ff001a0ae70f0004180002630022,0x416001a041303f503ff03fe0df10f000ffd12760ae700ec0b1c00880b,0x37004190bd40b1c00880c,0x3041900000b1c00880d,0x40f040e0417038b040104180ffb136218d91ad40fcf04180d08018223,0x408041c03090d08018225,0x41b037003560030041600250b1b0bd4142b14a40df107800746000833,0x35f041e06dd0746000835]
private def page419 : Pages := .branch page23 page418
private def page420 : Pages := .branch page419 page286
private def page421 : Pages := .branch page288 page291
private def page422 : Pages := .branch page420 page421
private def page423 : Pages := .page #[0x489001a048f0487046d046c0ed10f0011f112700b65003c0b7000880b,0x48a04900b940b7000880c,0x3049000000b7000880d,0x4810473147c074c1bc80002420032,0x475047f143506ed1b230002668032,0x492048a04750481048904730b6f0b941435147c0ed1074c07de000833,0x1a04950f0007de000834,0x47f04960489001a0475048a06ed07220ed10f0014350b9408de008c23,0x49204970b6f08de008c25,0x48c048b04940493047804771a371a941b231bc8036b0d2f10e2018833,0x48d0499039a10e2018834,0x48504990d6010e2018835,0x484002f1dcf1e0000300002c80042,0x484002d1dcf00001dcf0002c58042,0x2f049c1e0000301e300002420042,0x49d002d1dcf00001dcf0002668042]
private def page424 : Pages := .branch page26 page423
private def page425 : Pages := .branch page424 page296
private def page426 : Pages := .page #[0x309037f038c038b036603270fb9154c15c71ad40dc505340cd0018223,0x372039001cf0cd0018225,0x376001e038400070350034f1a2f1e001b291e000e2d03a60b60008a13,0x2103920f000b60008a14,0x108039202d30b60008a15,0x37e0358003d00430369036c0d6e0cab0b48081d1b090c28101a010c1b,0x3803951c24101a010c1c,0x38f037003560030036e00250a030bd4142b14a40bfb07800590000833,0x35f039706dd0590000835,0x38c038b036900380372035815c71ad41b091c2401cf0cab0fb8018833,0x37e03990d6e0fb8018835,0x37803520398001a03740370125f155e0c6d0f0011430bd407fe008e23,0x38f039b0a0307fe008e25,0x3940021039c007f037603520e330f00120116801a2f155e08a8000a3b,0x1e039d1e0008a8000a3c,0x378039d125f08a8000a3d]
private def page427 : Pages := .branch page298 page426
private def page428 : Pages := .branch page425 page427
private def page429 : Pages := .branch page422 page428
private def page430 : Pages := .page #[0x447044f03c010cc018834,0x37e044f0d6e10cc018835,0x43a007f044c044403c7001a153516800b570bb212a10f000466000e23,0x44304520e8d0466000e25,0x453043c0443001a043a044412f314fe0e8d0f0015350bb20a1e008e23,0x44c04540b570a1e008e25,0x43300210455007f043d043c0e950f00157516801ba314fe0902000a3b,0x453045612f30902000a3d,0x43f002f1d691e0000960002c80042,0x2f04581e0000961e960002420042,0x35600300361002f035f0458142b14a41d871e0006dd009606de000c43,0x44e045a076e06de000c44,0x2d045b035f044e036100300000009006dd076e1d8714a4096a009033,0x2f045c1e00096a009034,0x356045c142b096a009035,0x3690038037a0459037e043f1b091c241d871e960d6e1d691094018c43]
private def page431 : Pages := .branch page28 page430
private def page432 : Pages := .branch page431 page307
private def page433 : Pages := .page #[0x108034e02d30b5a008a15,0x35000210349007f034d03460e2d0f0010d316801a1d156008a2000a3b,0x1e03511e0008a2000a3c,0x34b0351117d08a2000a3d,0x34b035202fe001a034900c2117d155e0ba90f0010d30c96070c008e23,0x314035409cb070c008e25,0x142b018031,0xcc03560dfe142b062d0002ec8032,0x3560025142b07800cab0002630032,0x357002502fe001a035600c2062d07800ba90f00142b0c960820008c23,0x30035914a40820008c24,0x355007f03560030034b002510d71680142b14a4117d07800b60000e33,0x357035b062d0b60000e35,0x356003000bc002f035700b9142b14a41d0b1e00062d016206de000c43,0x25035d078006de000c44,0x2d035d000006de000c45]
private def page434 : Pages := .branch page309 page433
private def page435 : Pages := .branch page432 page434
private def page436 : Pages := .branch page149 page317
private def page437 : Pages := .page #[0x10803bb000303b603ab03aa02d30362000001861b5912920b8200040b,0x703d01e000b8200040c,0x3cf03d00ff50b8200040d,0x3b0001009ed000009ed000266801a,0x1003ac004703ce03b003af000001f6040f06ac09ed015a09f8008603,0x3b03d40b4809f8008604,0x1403d4000009f8008605,0x4c03c803d3039603b20043040f081209ed0c0a03ad081d0ef601801b,0x3c903d706b80ef601801c,0x3b703be0a4d0cf1173f0002668022,0x3b7001a0a4d0f0004b20002630022,0x3be001a03cf03d103b703b60cf10f000ff5127e0a4d01860aa200880b,0x37003db0bd40aa200880c,0x303db00000aa200880d,0x3cb03ca03d9038b03b903da0feb1418173f1ad40f1b04b20cfa018223,0x3c003de02890cfa018225]
private def page438 : Pages := .branch page319 page437
private def page439 : Pages := .branch page436 page438
private def page440 : Pages := .branch page435 page439
private def page441 : Pages := .branch page429 page440
private def page442 : Pages := .page #[0x3042e00000b4000880d,0x40d001e04260007040404031b9f1e001b9b1e000e8f03440bc2008a13,0x2104310f000bc2008a14,0x108043102d30bc2008a15,0x430042803560030042700250b3f0bcc142b14a40e4f07800776000833,0x35f043406dd0776000835,0x42a04290369003804210358196b1acc1b091c2403330cab10bc018833,0x42b043603e410bc018834,0x37e04360d6e10bc018835,0x3c7040c0435001a0423042812a115020e530f0014ef0bcc09f6008e23,0x43004390b3f09f6008e25,0x4330021043a007f040d040c0e950f00153516801b9f15020902000a3b,0x1e043b1e000902000a3c,0x3c7043b12a10902000a3d,0x3690038037a0379037e037d1b091c241d871ea20d6e1d3d1092018c43,0x437043e0cd71092018c44]
private def page443 : Pages := .branch page34 page442
private def page444 : Pages := .branch page443 page329
private def page445 : Pages := .branch page331 page334
private def page446 : Pages := .branch page444 page445
private def page447 : Pages := .branch page168 page339
private def page448 : Pages := .page #[0x1403ae000009ee008605,0x4c03a203ad0396038a0043040f085e09cf0c0a039d081d0ef601801b,0x3d03b10b480ef601801d,0x38f03980a030c6d16710002668022,0x38f001a0a030f0004fc0002630022,0x398001a03a803aa038f038e0c6d0f000feb12920a0301d00a4e00880b,0x37003b50bd40a4e00880c,0x303b500000a4e00880d,0x3a503a403b3038b039103b40fbd146416711ad40e9f04fc0cd2018223,0x39a03b802490cd2018225,0x39f001e03ab0007039403931b071e001b591e000e3303a00b9e008a13,0x2103ba0f000b9e008a14,0x10803ba02d30b9e008a15,0x3b7037003560030039800250a4d0bd4142b14a40c6d07800614000833,0x35f03bd06dd0614000835,0x3b3038b03690038039a035816711ad41b091c2402490cab0ff8018833]
private def page449 : Pages := .branch page341 page448
private def page450 : Pages := .branch page447 page449
private def page451 : Pages := .branch page446 page450
private def page452 : Pages := .page #[0x108046e02d30bd2008a15,0x45d044e1496076e1c040002420032,0x46d04650356045d0464044e0b650ba2142b14960eb5076e07b4000833,0x1a04720f0007b4000834,0x35f04730464001a0356046506dd074c0eb50f00142b0ba208d0008c23,0x46d04740b6508d0008c25,0x467046603690471045104501a0d1aa21b091c04035d0d0b10d8018833,0x468047603a810d8018834,0x46104760d6c10d8018835,0x460002f1d9f1e0000600002c80042,0x460002d1d9f00001d9f0002c58042,0x2f04791e0000601e600002420042,0x47a002d1d9f00001d9f0002668042,0x475045d047a002f035f0479143514961d9f1e0006dd006006ee000c43,0x473047d074c06ee000c44,0x2d047d000006ee000c45]
private def page453 : Pages := .branch page39 page452
private def page454 : Pages := .branch page453 page350
private def page455 : Pages := .page #[0x30036f14a408d0008c24,0x326036203690038032e035815751b841b091c2401970cab0f96018833,0x36a03710dc60f96018835,0x35c0352036e001a03550370118d155e0bfb0f0010d70bd40778008e23,0x314037309cb0778008e25,0x35000210374007f035303520e2d0f00114316801a1f155e08a2000a3b,0x35c0375118d08a2000a3d,0x374007f03560030035c002511431680142b14a4118d07800b82000e33,0x35f037706dd0b82000e35,0x2f035e1e0000a21ea20002420042,0x361002d1d8700001d870002668042,0x361035e1d8700a21ce50002630042,0x3690038037a0379036a037b1b091c241d871ea20dc61ce51092018c43,0x358037c0cab1092018c44,0x5a037c1e001092018c45,0x364032302b81294154c000242000a]
private def page456 : Pages := .branch page352 page455
private def page457 : Pages := .branch page454 page456
private def page458 : Pages := .branch page186 page360
private def page459 : Pages := .page #[0x303d10000127e127e000263000a,0x303dc001403d503cf03ce00000132000001500ff506ac0bec000203,0x3d103f1127e0bec000204,0x4703f1040f0bec000205,0x10803e1000303dc03d203d102d30348000001321b77127e0b8a00040b,0x703f41e000b8a00040c,0x3f303f40ffb0b8a00040d,0x3d803e4083d0c0001e00004d0001a,0x1003f7004703f203d603d5000001e0040f069209f701500a08008603,0x3b03f80b480a08008604,0x1403f800000a08008605,0x3dd03e60aa10d79181b0002668022,0x3dd001a0aa10f00045e0002630022,0x3e6001a03f303f503dd03dc0d790f000ffb12760aa101320ae800880b,0x37003fd0bd40ae800880c,0x303fd00000ae800880d]
private def page460 : Pages := .branch page362 page459
private def page461 : Pages := .branch page458 page460
private def page462 : Pages := .branch page457 page461
private def page463 : Pages := .branch page451 page462
private def page464 : Pages := .branch page441 page463
private def page465 : Pages := .branch page417 page464
private def data4 : Reader 9 := page465.read (by decide)
private def assumptions4 : List (Fact 9) := [(.bound 3 (.pos .diff) (-1039)),(.bound 6 (.neg .y) (-2520)),(.bound 2 (.neg .y) (-362)),(.bound 6 (.neg .y) (-2582))]
private theorem part4_0 : Segment initial assumptions4 data4 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part4_48 : Segment initial assumptions4 data4 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part4_96 : Segment initial assumptions4 data4 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part4_144 : Segment initial assumptions4 data4 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part4_192 : Segment initial assumptions4 data4 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part4_240 : Segment initial assumptions4 data4 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part4_288 : Segment initial assumptions4 data4 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part4_336 : Segment initial assumptions4 data4 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part4_384 : Segment initial assumptions4 data4 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part4_432 : Segment initial assumptions4 data4 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part4_480 : Segment initial assumptions4 data4 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part4_528 : Segment initial assumptions4 data4 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part4_576 : Segment initial assumptions4 data4 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part4_624 : Segment initial assumptions4 data4 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part4_672 : Segment initial assumptions4 data4 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part4_720 : Segment initial assumptions4 data4 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part4_768 : Segment initial assumptions4 data4 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part4_816 : Segment initial assumptions4 data4 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part4_864 : Segment initial assumptions4 data4 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part4_912 : Segment initial assumptions4 data4 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part4_960 : Segment initial assumptions4 data4 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part4_1008 : Segment initial assumptions4 data4 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem part4_1056 : Segment initial assumptions4 data4 1056 1104 := segment_of_test 1056 48 (by decide +kernel)
private theorem part4_1104 : Segment initial assumptions4 data4 1104 1152 := segment_of_test 1104 48 (by decide +kernel)
private theorem part4_1152 : Segment initial assumptions4 data4 1152 1192 := segment_of_test 1152 40 (by decide +kernel)
private theorem leaf4 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 3) (.pos .diff) (-1039)) (hr2 : Upper (p 6) (.neg .y) (-2520)) (hr3 : Upper (p 2) (.neg .y) (-362)) (hr4 : Upper (p 6) (.neg .y) (-2582)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions4) (read:=data4) (last:=1191) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part4_0 (append_segment part4_48 part4_96)) (append_segment part4_144 (append_segment part4_192 part4_240))) (append_segment (append_segment part4_288 (append_segment part4_336 part4_384)) (append_segment part4_432 (append_segment part4_480 part4_528)))) (append_segment (append_segment (append_segment part4_576 (append_segment part4_624 part4_672)) (append_segment part4_720 (append_segment part4_768 part4_816))) (append_segment (append_segment part4_864 (append_segment part4_912 part4_960)) (append_segment (append_segment part4_1008 part4_1056) (append_segment part4_1104 part4_1152))))) (by decide +kernel)
  unfold assumptions4
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> assumption
private def page466 : Pages := .page #[0x180037077f0a9512150002668022,0x1700370f000a95046a0002478022,0x3f000d01ec0780096c0002420002,0x81c038019,0x430015081c095b013f0002ec801a,0x440036000e000d0015003f013f046a00000780095b01ec0a3c008603,0x3b00450b480a3c008604,0x14004500000a3c008605,0x1800170047003b00370036077f0f000a3b0b480a95046a0b0200081b,0x1a00480f000b0200081c,0x440048013f0b0200081d,0x2a00300047003b0026004912b714a40a3b0b48000003fe05f6000c1b,0x25004b078005f6000c1c,0x44004b013f05f6000c1d,0x430047081c0a3b021f0002ec801a,0x4e004c021f018a00001e]
private def page467 : Pages := .branch page0 page466
private def page468 : Pages := .branch page467 page11
private def page469 : Pages := .branch page23 page34
private def page470 : Pages := .branch page468 page469
private def data5 : Reader 9 := page470.read (by decide)
private def assumptions5 : List (Fact 9) := [(.bound 3 (.neg .diff) 1038)]
private theorem part5_0 : Segment initial assumptions5 data5 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part5_48 : Segment initial assumptions5 data5 48 80 := segment_of_test 48 32 (by decide +kernel)
private theorem leaf5 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 3) (.neg .diff) 1038) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions5) (read:=data5) (last:=79) hs hd ?_ (append_segment part5_0 part5_48) (by decide +kernel)
  unfold assumptions5
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 9 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 3) .diff (-1039) with hl1 | hr1
  · rcases alternatives (p 6) .y 2519 with hl2 | hr2
    · exact leaf1 p hs hd hl1 hl2
    · rcases alternatives (p 2) .y 361 with hl3 | hr3
      · exact leaf2 p hs hd hl1 hr2 hl3
      · rcases alternatives (p 6) .y 2581 with hl4 | hr4
        · exact leaf3 p hs hd hl1 hr2 hr3 hl4
        · exact leaf4 p hs hd hl1 hr2 hr3 hr4
  · exact leaf5 p hs hd hr1
end CirclePackingQuarter.C0000000001050B0D

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C00000000020B0D03
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v3 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v4 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v7 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v9 : Box := ⟨⟨0,722⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v10 : Box := ⟨⟨1198,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v11 : Box := ⟨⟨0,960⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v12 : Box := ⟨⟨1920,2642⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v13 : Box := ⟨⟨3118,3840⟩,⟨960,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v14 : Box := ⟨⟨0,722⟩,⟨2396,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v15 : Box := ⟨⟨1198,1920⟩,⟨1920,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v16 : Box := ⟨⟨2880,3840⟩,⟨2158,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v17 : Box := ⟨⟨960,1920⟩,⟨3118,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v18 : Box := ⟨⟨1198,1559⟩,⟨1920,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v19 : Box := ⟨⟨0,722⟩,⟨0,171⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v20 : Box := ⟨⟨0,521⟩,⟨1355,1436⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v21 : Box := ⟨⟨0,361⟩,⟨2799,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v22 : Box := ⟨⟨1198,1559⟩,⟨1920,2485⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v23 : Box := ⟨⟨960,1920⟩,⟨3275,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v24 : Box := ⟨⟨655,722⟩,⟨0,81⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v25 : Box := ⟨⟨1740,1743⟩,⟨676,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v26 : Box := ⟨⟨0,67⟩,⟨1355,1388⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v27 : Box := ⟨⟨2639,2642⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v28 : Box := ⟨⟨0,361⟩,⟨2847,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v29 : Box := ⟨⟨1740,1743⟩,⟨676,678⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v30 : Box := ⟨⟨2639,2642⟩,⟨1918,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v31 : Box := ⟨⟨2668,361⟩,⟨2847,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v32 : Box := ⟨⟨1198,(-1109)⟩,⟨2438,2485⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v33 : Box := ⟨⟨1560,1920⟩,⟨1920,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v34 : Box := ⟨⟨1198,1895⟩,⟨0,581⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v35 : Box := ⟨⟨1920,2485⟩,⟨960,1417⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v36 : Box := ⟨⟨3275,3840⟩,⟨960,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v37 : Box := ⟨⟨1560,1920⟩,⟨2185,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v38 : Box := ⟨⟨2929,3840⟩,⟨2158,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v39 : Box := ⟨⟨960,1920⟩,⟨3383,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v40 : Box := ⟨⟨0,474⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v41 : Box := ⟨⟨1421,1895⟩,⟨0,311⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v42 : Box := ⟨⟨2011,2403⟩,⟨1106,1359⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v43 : Box := ⟨⟨3448,3840⟩,⟨960,1645⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v44 : Box := ⟨⟨1560,1920⟩,⟨2389,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v45 : Box := ⟨⟨3015,3840⟩,⟨2195,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v46 : Box := ⟨⟨960,1420⟩,⟨3383,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v47 : Box := ⟨⟨0,438⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v48 : Box := ⟨⟨1457,1690⟩,⟨0,150⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v49 : Box := ⟨⟨2170,2368⟩,⟨1209,1337⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v50 : Box := ⟨⟨3642,3840⟩,⟨960,1586⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v51 : Box := ⟨⟨1560,1818⟩,⟨2514,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v52 : Box := ⟨⟨3015,3840⟩,⟨2254,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v53 : Box := ⟨⟨960,1420⟩,⟨3587,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v54 : Box := ⟨⟨1457,1614⟩,⟨0,102⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v55 : Box := ⟨⟨2496,2352⟩,⟨1235,1337⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v56 : Box := ⟨⟨3699,3840⟩,⟨960,1586⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v57 : Box := ⟨⟨1733,1589⟩,⟨2514,2567⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v58 : Box := ⟨⟨960,1045⟩,⟨3787,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
def initial : Vector Box 9 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7,v8],rfl⟩
private def e1 : List (Edit 9) := [.pair 0 1 .x 1198,.pair 0 2 .y 1198,.pair 3 4 .x 1198,.pair 2 5 .y 1198,.pair 5 6 .x 1198,.pair 4 7 .y 1198,.pair 6 8 .y 1198,.pair 0 2 .y 1198]
private def s1 : Vector Box 9 := ⟨#[v9,v10,v11,v12,v13,v14,v15,v16,v17],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def b2 : Vector Box 9 := ⟨#[v9,v10,v11,v12,v13,v14,v18,v16,v17],rfl⟩
private theorem bc2 : lowerBranch s1 6 .x 1559 = b2 := by decide +kernel
private def e3 : List (Edit 9) := [.pair 5 6 .x 1198,.pair 6 8 .y 1355,.pair 2 6 .x 836,.pair 0 2 .y 1354,.pair 2 5 .y 1354,.pair 2 6 .x 1038,.pair 0 2 .y 1355,.pair 2 5 .y 1444]
private def s3 : Vector Box 9 := ⟨#[v19,v10,v20,v12,v13,v21,v22,v16,v23],rfl⟩
private theorem c3 : e3.foldl (perform 1536) b2 = s3 := by decide +kernel
private def e4 : List (Edit 9) := [.pair 2 6 .x 1039,.pair 2 0 .x 542,.pair 0 2 .y 1355,.pair 2 5 .y 1492,.pair 0 1 .x 1198,.pair 0 1 .y 676,.pair 2 0 .x 655,.pair 1 3 .x 899]
private def s4 : Vector Box 9 := ⟨#[v24,v25,v26,v27,v13,v28,v22,v16,v23],rfl⟩
private theorem c4 : e4.foldl (perform 1536) s3 = s4 := by decide +kernel
private def e5 : List (Edit 9) := [.pair 1 3 .y 1242,.pair 2 5 .x 174,.pair 1 6 .y 1435,.pair 6 3 .x 1427,.pair 3 6 .y 520,.pair 6 5 .x 1470]
private def s5 : Vector Box 9 := ⟨#[v24,v29,v26,v30,v13,v31,v32,v16,v23],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private theorem n2 : ¬ ∃ p : Fin 9 → Point, fits b2 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h3 := edits_sound h0 hd e3
  rw [c3] at h3
  have h4 := edits_sound h3 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have inv : ((s5[5]).span .x).hi < ((s5[5]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h5 5) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b6 : Vector Box 9 := ⟨#[v9,v10,v11,v12,v13,v14,v33,v16,v17],rfl⟩
private theorem bc6 : upperBranch s1 6 .x 1559 = b6 := by decide +kernel
private def e7 : List (Edit 9) := [.pair 3 6 .y 1089,.pair 6 8 .y 1198,.pair 3 4 .x 1355,.pair 3 6 .y 1225,.pair 6 7 .x 1369,.pair 6 8 .y 1198,.pair 1 3 .x 590,.pair 1 3 .y 836]
private def s7 : Vector Box 9 := ⟨#[v9,v34,v11,v35,v36,v14,v37,v38,v39],rfl⟩
private theorem c7 : e7.foldl (perform 1536) b6 = s7 := by decide +kernel
private def e8 : List (Edit 9) := [.pair 4 7 .y 1235,.pair 0 1 .x 1421,.pair 1 3 .x 590,.pair 1 3 .y 1106,.pair 3 4 .x 1437,.pair 3 6 .y 1283,.pair 6 7 .x 1455,.pair 8 6 .x 500]
private def s8 : Vector Box 9 := ⟨#[v40,v41,v11,v42,v43,v14,v44,v45,v46],rfl⟩
private theorem c8 : e8.foldl (perform 1536) s7 = s8 := by decide +kernel
private def e9 : List (Edit 9) := [.pair 6 8 .y 1198,.pair 0 1 .x 1457,.pair 1 3 .x 713,.pair 1 3 .y 1209,.pair 3 4 .x 1472,.pair 6 3 .x 550,.pair 3 6 .y 1305,.pair 4 7 .y 1294]
private def s9 : Vector Box 9 := ⟨#[v47,v48,v11,v49,v50,v14,v51,v52,v53],rfl⟩
private theorem c9 : e9.foldl (perform 1536) s8 = s9 := by decide +kernel
private def e10 : List (Edit 9) := [.pair 8 6 .x 773,.pair 6 8 .y 1273,.pair 1 3 .x 754,.pair 1 3 .y 1235,.pair 3 4 .x 1488,.pair 6 3 .x 763]
private def s10 : Vector Box 9 := ⟨#[v47,v54,v11,v55,v56,v14,v57,v52,v58],rfl⟩
private theorem c10 : e10.foldl (perform 1536) s9 = s10 := by decide +kernel
private theorem n6 : ¬ ∃ p : Fin 9 → Point, fits b6 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h7 := edits_sound h0 hd e7
  rw [c7] at h7
  have h8 := edits_sound h7 hd e8
  rw [c8] at h8
  have h9 := edits_sound h8 hd e9
  rw [c9] at h9
  have h10 := edits_sound h9 hd e10
  rw [c10] at h10
  have inv : ((s10[3]).span .x).hi < ((s10[3]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h10 3) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
theorem impossible : ¬ ∃ p : Fin 9 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  rcases branch_choice h1 6 .x 1559 with hb | hb
  · rw [bc2] at hb
    exact n2 ⟨p,hb,hd⟩
  · rw [bc6] at hb
    exact n6 ⟨p,hb,hd⟩
end CirclePackingQuarter.C00000000020B0D03

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C00000000020E050D
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v5 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v6 : Box := ⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v7 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v9 : Box := ⟨⟨0,960⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v10 : Box := ⟨⟨1920,2642⟩,⟨0,484⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v11 : Box := ⟨⟨3118,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v12 : Box := ⟨⟨0,960⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v13 : Box := ⟨⟨1920,2880⟩,⟨1198,1682⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v14 : Box := ⟨⟨960,1682⟩,⟨1920,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v15 : Box := ⟨⟨2158,2642⟩,⟨2396,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v16 : Box := ⟨⟨3356,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v17 : Box := ⟨⟨960,1920⟩,⟨3118,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v18 : Box := ⟨⟨1920,2642⟩,⟨0,327⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v19 : Box := ⟨⟨0,734⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v20 : Box := ⟨⟨1920,2880⟩,⟨1198,1525⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v21 : Box := ⟨⟨960,1444⟩,⟨1920,2559⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v22 : Box := ⟨⟨2158,2642⟩,⟨2553,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v23 : Box := ⟨⟨960,1806⟩,⟨3201,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v24 : Box := ⟨⟨2158,2400⟩,⟨2553,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v25 : Box := ⟨⟨2162,187⟩,⟨1198,1394⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v26 : Box := ⟨⟨1015,(-960)⟩,⟨2153,2218⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v27 : Box := ⟨⟨2367,2400⟩,⟨2815,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v28 : Box := ⟨⟨2401,2642⟩,⟨2553,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v29 : Box := ⟨⟨1920,2642⟩,⟨0,249⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v30 : Box := ⟨⟨1920,2773⟩,⟨1276,1525⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v31 : Box := ⟨⟨2401,2642⟩,⟨2598,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v32 : Box := ⟨⟨3599,3840⟩,⟨1920,2346⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v33 : Box := ⟨⟨960,1740⟩,⟨3201,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v34 : Box := ⟨⟨1920,2642⟩,⟨0,227⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v35 : Box := ⟨⟨0,661⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v36 : Box := ⟨⟨1920,2718⟩,⟨1298,1525⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v37 : Box := ⟨⟨960,1444⟩,⟨1920,2518⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v38 : Box := ⟨⟨2401,2642⟩,⟨2653,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v39 : Box := ⟨⟨960,1696⟩,⟨3242,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v40 : Box := ⟨⟨1920,2642⟩,⟨0,214⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v41 : Box := ⟨⟨0,620⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v42 : Box := ⟨⟨1939,2706⟩,⟨1311,1515⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v43 : Box := ⟨⟨960,1444⟩,⟨1920,2478⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v44 : Box := ⟨⟨2401,2642⟩,⟨2676,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v45 : Box := ⟨⟨960,1669⟩,⟨3282,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v46 : Box := ⟨⟨1920,2642⟩,⟨0,196⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v47 : Box := ⟨⟨0,597⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v48 : Box := ⟨⟨1966,2699⟩,⟨1319,1502⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v49 : Box := ⟨⟨960,1444⟩,⟨1920,2464⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v50 : Box := ⟨⟨2401,2642⟩,⟨2697,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v51 : Box := ⟨⟨960,1618⟩,⟨3296,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v52 : Box := ⟨⟨1920,2642⟩,⟨0,168⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v53 : Box := ⟨⟨0,576⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v54 : Box := ⟨⟨1987,2696⟩,⟨1324,1492⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v55 : Box := ⟨⟨960,1444⟩,⟨1920,2453⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v56 : Box := ⟨⟨2401,2642⟩,⟨2711,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v57 : Box := ⟨⟨960,1602⟩,⟨3307,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v58 : Box := ⟨⟨1920,2642⟩,⟨0,161⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v59 : Box := ⟨⟨0,550⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v60 : Box := ⟨⟨2000,2695⟩,⟨1325,1486⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v61 : Box := ⟨⟨960,1444⟩,⟨1920,2446⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v62 : Box := ⟨⟨2401,2642⟩,⟨2718,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v63 : Box := ⟨⟨960,1595⟩,⟨3314,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v64 : Box := ⟨⟨1920,2642⟩,⟨0,155⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v65 : Box := ⟨⟨0,545⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v66 : Box := ⟨⟨2014,2694⟩,⟨1326,1481⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v67 : Box := ⟨⟨960,1444⟩,⟨1920,2442⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v68 : Box := ⟨⟨2401,2642⟩,⟨2724,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v69 : Box := ⟨⟨960,1588⟩,⟨3318,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v70 : Box := ⟨⟨1920,2642⟩,⟨0,153⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v71 : Box := ⟨⟨0,541⟩,⟨1198,1919⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v72 : Box := ⟨⟨2017,2693⟩,⟨1326,1479⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v73 : Box := ⟨⟨960,1444⟩,⟨1920,2439⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v74 : Box := ⟨⟨2401,2642⟩,⟨2727,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v75 : Box := ⟨⟨960,1585⟩,⟨3321,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v76 : Box := ⟨⟨0,960⟩,⟨0,721⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v77 : Box := ⟨⟨1920,2642⟩,⟨0,152⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v78 : Box := ⟨⟨0,539⟩,⟨1198,1918⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v79 : Box := ⟨⟨2018,2693⟩,⟨1326,1478⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v80 : Box := ⟨⟨960,1444⟩,⟨1920,2438⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v81 : Box := ⟨⟨2401,2642⟩,⟨2728,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v82 : Box := ⟨⟨960,1584⟩,⟨3322,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v83 : Box := ⟨⟨0,960⟩,⟨0,720⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v84 : Box := ⟨⟨1920,2642⟩,⟨0,151⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v85 : Box := ⟨⟨0,538⟩,⟨1198,1917⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v86 : Box := ⟨⟨2019,2693⟩,⟨1326,1477⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v87 : Box := ⟨⟨960,1444⟩,⟨1920,2437⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v88 : Box := ⟨⟨2401,2642⟩,⟨2729,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v89 : Box := ⟨⟨960,1583⟩,⟨3323,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v90 : Box := ⟨⟨0,960⟩,⟨0,719⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v91 : Box := ⟨⟨2019,2693⟩,⟨1326,1401⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v92 : Box := ⟨⟨0,710⟩,⟨0,556⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v93 : Box := ⟨⟨1920,2066⟩,⟨0,75⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v94 : Box := ⟨⟨0,538⟩,⟨1361,1917⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v95 : Box := ⟨⟨2547,2693⟩,⟨1326,1373⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v96 : Box := ⟨⟨2401,2488⟩,⟨2833,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v97 : Box := ⟨⟨3753,3840⟩,⟨2153,2346⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v98 : Box := ⟨⟨0,576⟩,⟨0,494⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v99 : Box := ⟨⟨1920,2007⟩,⟨0,47⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v100 : Box := ⟨⟨2398,349⟩,⟨1423,1917⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v101 : Box := ⟨⟨2606,2693⟩,⟨1326,1373⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v102 : Box := ⟨⟨1095,(-954)⟩,⟨1920,2235⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v103 : Box := ⟨⟨2019,2693⟩,⟨1402,1477⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v104 : Box := ⟨⟨2609,2642⟩,⟨0,12⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v105 : Box := ⟨⟨2122,2127⟩,⟨1434,1440⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v106 : Box := ⟨⟨960,965⟩,⟨2431,2437⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v107 : Box := ⟨⟨2508,2642⟩,⟨2836,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v108 : Box := ⟨⟨960,1481⟩,⟨3323,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v109 : Box := ⟨⟨1569,965⟩,⟨2431,2437⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v110 : Box := ⟨⟨960,356⟩,⟨3323,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
def initial : Vector Box 9 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7,v8],rfl⟩
private def e1 : List (Edit 9) := [.pair 1 2 .x 1198,.pair 0 3 .y 1198,.pair 1 4 .y 1198,.pair 4 6 .y 1198,.pair 5 6 .x 1198,.pair 6 7 .x 1198,.pair 5 8 .y 1198,.pair 1 4 .y 1198]
private def s1 : Vector Box 9 := ⟨#[v9,v10,v11,v12,v13,v14,v15,v16,v17],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 9) := [.pair 4 6 .y 1355,.pair 5 6 .x 1198,.pair 8 6 .x 836,.pair 1 4 .y 1198,.pair 3 5 .x 520,.pair 5 8 .y 1281,.pair 3 5 .x 710]
private def s2 : Vector Box 9 := ⟨#[v9,v18,v11,v19,v20,v21,v22,v16,v23],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def b3 : Vector Box 9 := ⟨#[v9,v18,v11,v19,v20,v21,v24,v16,v23],rfl⟩
private theorem bc3 : lowerBranch s2 6 .x 2400 = b3 := by decide +kernel
private def e4 : List (Edit 9) := [.pair 5 6 .x 1198,.pair 5 6 .y 531,.pair 3 5 .x 1015,.pair 3 5 .y 955,.pair 5 6 .x 1352,.pair 5 6 .y 662,.pair 5 3 .x 1147]
private def s4 : Vector Box 9 := ⟨#[v9,v18,v11,v25,v20,v26,v27,v16,v23],rfl⟩
private theorem c4 : e4.foldl (perform 1536) b3 = s4 := by decide +kernel
private theorem n3 : ¬ ∃ p : Fin 9 → Point, fits b3 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h4 := edits_sound h0 hd e4
  rw [c4] at h4
  have inv : ((s4[3]).span .x).hi < ((s4[3]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h4 3) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b5 : Vector Box 9 := ⟨#[v9,v18,v11,v19,v20,v21,v28,v16,v23],rfl⟩
private theorem bc5 : upperBranch s2 6 .x 2400 = b5 := by decide +kernel
private def e6 : List (Edit 9) := [.pair 6 7 .x 1198,.pair 7 6 .y 534,.pair 4 7 .x 1019,.pair 1 4 .y 1243,.pair 4 6 .y 1355,.pair 4 7 .x 1067,.pair 8 6 .x 902,.pair 1 4 .y 1276]
private def s6 : Vector Box 9 := ⟨#[v9,v29,v11,v19,v30,v21,v31,v32,v33],rfl⟩
private theorem c6 : e6.foldl (perform 1536) b5 = s6 := by decide +kernel
private def e7 : List (Edit 9) := [.pair 4 6 .y 1355,.pair 4 7 .x 1101,.pair 5 8 .y 1322,.pair 8 6 .x 946,.pair 1 4 .y 1298,.pair 3 5 .x 783,.pair 4 6 .y 1355,.pair 4 7 .x 1122]
private def s7 : Vector Box 9 := ⟨#[v9,v34,v11,v35,v36,v37,v38,v32,v39],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
private def e8 : List (Edit 9) := [.pair 5 8 .y 1347,.pair 8 6 .x 973,.pair 1 4 .y 1311,.pair 3 5 .x 824,.pair 5 4 .x 979,.pair 4 6 .y 1365,.pair 4 7 .x 1134,.pair 5 8 .y 1362]
private def s8 : Vector Box 9 := ⟨#[v9,v40,v11,v41,v42,v43,v44,v32,v45],rfl⟩
private theorem c8 : e8.foldl (perform 1536) s7 = s8 := by decide +kernel
private def e9 : List (Edit 9) := [.pair 8 6 .x 1001,.pair 1 4 .y 1319,.pair 3 5 .x 847,.pair 5 4 .x 1006,.pair 4 6 .y 1378,.pair 4 7 .x 1141,.pair 5 8 .y 1376,.pair 8 6 .x 1024]
private def s9 : Vector Box 9 := ⟨#[v9,v46,v11,v47,v48,v49,v50,v32,v51],rfl⟩
private theorem c9 : e9.foldl (perform 1536) s8 = s9 := by decide +kernel
private def e10 : List (Edit 9) := [.pair 1 4 .y 1323,.pair 3 5 .x 868,.pair 5 4 .x 1027,.pair 4 6 .y 1388,.pair 4 7 .x 1144,.pair 5 8 .y 1387,.pair 8 6 .x 1040,.pair 1 4 .y 1324]
private def s10 : Vector Box 9 := ⟨#[v9,v52,v11,v53,v54,v55,v56,v32,v57],rfl⟩
private theorem c10 : e10.foldl (perform 1536) s9 = s10 := by decide +kernel
private def e11 : List (Edit 9) := [.pair 3 5 .x 884,.pair 5 4 .x 1040,.pair 4 6 .y 1394,.pair 4 7 .x 1145,.pair 5 8 .y 1394,.pair 8 6 .x 1047,.pair 1 4 .y 1325,.pair 3 5 .x 894]
private def s11 : Vector Box 9 := ⟨#[v9,v58,v11,v59,v60,v61,v62,v32,v63],rfl⟩
private theorem c11 : e11.foldl (perform 1536) s10 = s11 := by decide +kernel
private def e12 : List (Edit 9) := [.pair 5 4 .x 1049,.pair 4 6 .y 1399,.pair 4 7 .x 1146,.pair 5 8 .y 1398,.pair 8 6 .x 1054,.pair 1 4 .y 1326,.pair 3 5 .x 899,.pair 5 4 .x 1054]
private def s12 : Vector Box 9 := ⟨#[v9,v64,v11,v65,v66,v67,v68,v32,v69],rfl⟩
private theorem c12 : e12.foldl (perform 1536) s11 = s12 := by decide +kernel
private def e13 : List (Edit 9) := [.pair 4 6 .y 1401,.pair 4 7 .x 1147,.pair 5 8 .y 1401,.pair 8 6 .x 1057,.pair 1 4 .y 1326,.pair 3 5 .x 903,.pair 3 5 .y 520,.pair 5 4 .x 1057]
private def s13 : Vector Box 9 := ⟨#[v9,v70,v11,v71,v72,v73,v74,v32,v75],rfl⟩
private theorem c13 : e13.foldl (perform 1536) s12 = s13 := by decide +kernel
private def e14 : List (Edit 9) := [.pair 4 6 .y 1402,.pair 5 8 .y 1402,.pair 8 6 .x 1058,.pair 0 3 .y 1198,.pair 1 4 .y 1326,.pair 3 5 .x 905,.pair 3 5 .y 520,.pair 5 4 .x 1058]
private def s14 : Vector Box 9 := ⟨#[v76,v77,v11,v78,v79,v80,v81,v32,v82],rfl⟩
private theorem c14 : e14.foldl (perform 1536) s13 = s14 := by decide +kernel
private def e15 : List (Edit 9) := [.pair 4 6 .y 1403,.pair 5 8 .y 1403,.pair 8 6 .x 1059,.pair 0 3 .y 1198,.pair 1 4 .y 1326,.pair 3 5 .x 906,.pair 3 5 .y 520,.pair 5 4 .x 1059]
private def s15 : Vector Box 9 := ⟨#[v83,v84,v11,v85,v86,v87,v88,v32,v89],rfl⟩
private theorem c15 : e15.foldl (perform 1536) s14 = s15 := by decide +kernel
private def e16 : List (Edit 9) := [.pair 0 3 .y 1198]
private def s16 : Vector Box 9 := ⟨#[v90,v84,v11,v85,v86,v87,v88,v32,v89],rfl⟩
private theorem c16 : e16.foldl (perform 1536) s15 = s16 := by decide +kernel
private def b17 : Vector Box 9 := ⟨#[v90,v84,v11,v85,v91,v87,v88,v32,v89],rfl⟩
private theorem bc17 : lowerBranch s16 4 .y 1401 = b17 := by decide +kernel
private def e18 : List (Edit 9) := [.pair 1 4 .x 627,.pair 1 4 .y 1326,.pair 4 6 .y 1507,.pair 4 7 .x 1147,.pair 4 7 .y 827,.pair 6 7 .x 1352,.pair 0 1 .x 1356,.pair 0 3 .y 1361]
private def s18 : Vector Box 9 := ⟨#[v92,v93,v11,v94,v95,v87,v96,v97,v89],rfl⟩
private theorem c18 : e18.foldl (perform 1536) b17 = s18 := by decide +kernel
private def e19 : List (Edit 9) := [.pair 1 4 .x 686,.pair 1 4 .y 1326,.pair 3 5 .x 1095,.pair 5 6 .x 1198,.pair 5 6 .y 645,.pair 0 1 .x 1431,.pair 0 3 .y 1423,.pair 5 3 .x 1303]
private def s19 : Vector Box 9 := ⟨#[v98,v99,v11,v100,v101,v102,v96,v97,v89],rfl⟩
private theorem c19 : e19.foldl (perform 1536) s18 = s19 := by decide +kernel
private theorem n17 : ¬ ∃ p : Fin 9 → Point, fits b17 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h18 := edits_sound h0 hd e18
  rw [c18] at h18
  have h19 := edits_sound h18 hd e19
  rw [c19] at h19
  have inv : ((s19[3]).span .x).hi < ((s19[3]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h19 3) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b20 : Vector Box 9 := ⟨#[v90,v84,v11,v85,v103,v87,v88,v32,v89],rfl⟩
private theorem bc20 : upperBranch s16 4 .y 1401 = b20 := by decide +kernel
private def e21 : List (Edit 9) := [.pair 5 4 .x 1134,.pair 4 6 .x 414,.pair 4 6 .y 1434,.pair 8 6 .x 1161,.pair 4 1 .x 515,.pair 1 4 .y 1434,.pair 5 4 .x 1162,.pair 4 5 .y 997]
private def s21 : Vector Box 9 := ⟨#[v90,v104,v11,v85,v105,v106,v107,v32,v108],rfl⟩
private theorem c21 : e21.foldl (perform 1536) b20 = s21 := by decide +kernel
private def e22 : List (Edit 9) := [.pair 8 5 .x 609]
private def s22 : Vector Box 9 := ⟨#[v90,v104,v11,v85,v105,v109,v107,v32,v110],rfl⟩
private theorem c22 : e22.foldl (perform 1536) s21 = s22 := by decide +kernel
private theorem n20 : ¬ ∃ p : Fin 9 → Point, fits b20 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h21 := edits_sound h0 hd e21
  rw [c21] at h21
  have h22 := edits_sound h21 hd e22
  rw [c22] at h22
  have inv : ((s22[5]).span .x).hi < ((s22[5]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h22 5) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private theorem n5 : ¬ ∃ p : Fin 9 → Point, fits b5 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h6 := edits_sound h0 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have h8 := edits_sound h7 hd e8
  rw [c8] at h8
  have h9 := edits_sound h8 hd e9
  rw [c9] at h9
  have h10 := edits_sound h9 hd e10
  rw [c10] at h10
  have h11 := edits_sound h10 hd e11
  rw [c11] at h11
  have h12 := edits_sound h11 hd e12
  rw [c12] at h12
  have h13 := edits_sound h12 hd e13
  rw [c13] at h13
  have h14 := edits_sound h13 hd e14
  rw [c14] at h14
  have h15 := edits_sound h14 hd e15
  rw [c15] at h15
  have h16 := edits_sound h15 hd e16
  rw [c16] at h16
  rcases branch_choice h16 4 .y 1401 with hb | hb
  · rw [bc17] at hb
    exact n17 ⟨p,hb,hd⟩
  · rw [bc20] at hb
    exact n20 ⟨p,hb,hd⟩
theorem impossible : ¬ ∃ p : Fin 9 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  rcases branch_choice h2 6 .x 2400 with hb | hb
  · rw [bc3] at hb
    exact n3 ⟨p,hb,hd⟩
  · rw [bc5] at hb
    exact n5 ⟨p,hb,hd⟩
end CirclePackingQuarter.C00000000020E050D

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C0000000003010D0B
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 9 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x0,0x8008,0x10000,0x18000,0x10008,0x18008,0x5000400030002000100000000078000000780077f0780095c000203,0x8,0x700060f00095c000204,0x8000,0x900060000095c000205,0x18018,0x18,0x8018,0xd000c00090008000b000200000780000005a4077f0780095c008603,0x10018]
private def page1 : Pages := .page #[0x54003600ee00fe003400e40d6b0f0011b512c2167f0e5a0abe009023,0x56010019160abe009024,0x1b00fb000500c300f70007000004300000014c18cf0f000b3e00040b,0xf501020d930b3e00040d,0xee00fe00f5000700f900c311b512c20d930f000acf014c0ad200880b,0x5010400000ad200880d,0xff00160103001400fc00fb1cf31e0018d11e000acf04300ad2008a13,0x1901060f000ad2008a14,0x1b010600000ad2008a15,0x9b4010019,0x109000c09b407801134000242001a,0x10900c109b406cd02e6000247801a,0x1101090003006f00c1006d095b09b4000000b206cd00f8070c000603,0xc010c0780070c000604,0x9010c0000070c000605,0x10e000c0009010d0011006f070b078000000074095b00b2095c008603]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x3a007f01db105a018634,0x62007f136a105a018635,0x5400360079007b0034001e0d6b0f00111d1374167f0f000a5e009023,0x56008219160a5e009024,0x6f006d00b200f801aa0002420002,0x3006d000000f800f80002630002,0x6f000900b2000000b20002478002,0x73000701900f001090000242000a,0x5007100000d0f0d0f000266800a,0x1b001a0005007300150007000005a400000190167f0f000a9600040b,0x7100890d0f0a9600040d,0x81003a00860085006a0084031001db00b200f80fe301aa1078010603,0x69008b118e1078010604,0x5e008b00001078010605,0x880087008d00690075003a0d0f10901077118e0bbb01db105a01821b,0x81008e0310105a01821d]
private def page4 : Pages := .branch page2 page3
private def page5 : Pages := .page #[0x3f000c0b48078012c8000242001a,0xd000c000900080011003c00000780000005a4095b03c8095c008603,0x3f00410b48095c008604,0x42000901ec000001ec0002478002,0x2d2000001,0x42004401ec02d204be0002420002,0x30044000002d202d20002630002,0x11003f00030042000d0044095b0b48000001ec000002d20410000603,0x9004700000410000605,0x48000c000a000700110004040f0780095b0f00095b078004ea00860b,0x3f00490b4804ea00860c,0x11003f002a003000480025095b0b4812b714a4040f07800410000633,0xc004b07800410000634,0x31002f002a0030002d004c1c131e0012b714a4000003700410000e33,0x37004d05a40410000e34,0x26004d00000410000e35]
private def page6 : Pages := .page #[0x13f0056013c002f0125012417c519161d691e000da3056c0a4000103b,0x3601400f000a4000103c,0x4f0140040f0a4000103d,0x1b01330005011601290007000003f4000000ba19550f000b5200040b,0x11401430e170b5200040d,0x131013e00110109012f000c0cc70e18095b09b411ff07800b0400081b,0x136014512700b0400081c,0x10e0145070b0b0400081d,0x1470136010e014601310109120f1270070b076c0cc709b403c000881b,0x110148095b03c000881d,0x137001601440014013401331d8f1e0019691e000b0b03f40b14008a13,0x19014a0f000b14008a14,0x1b014a00000b14008a15,0x14c00190149013e013701360b130f000d1b0e181d8f12700b9c000a23,0x16014d1e000b9c000a24,0x147014d120f0b9c000a25]
private def page7 : Pages := .branch page5 page6
private def page8 : Pages := .page #[0xbc00bf0d7d0b2200040d,0xb900a602e8108106cd0004f4801a,0xc1000c00bc0007001100aa06cd07800d7d0f00095b015208c200860b,0x6700c20a0e08c200860c,0xbe00bd00a6006900ac003a0d7d10521081118e0d7d01db107601821b,0xb900c402e8107601821d,0xb000b500bc000700ae00c3119f12de0d7d0f000a89014c0ab800880b,0x500c600000ab800880d,0xc700bb0011006700b0000c0ab70e66095b0a0e119f07800ae200081b,0xc100c806cd0ae200081d,0xb6001600c0001400b300b21cc11e00189f1e000a8704780ab8008a13,0x1900ca0f000ab8008a14,0x1b00ca00000ab8008a15,0xcc001900c700bb00b600b50ab70f000ab70e661cc112de0b34000a23,0x1600cd1e000b34000a24,0xc900cd11af0b34000a25]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .branch page4 page9
private def page11 : Pages := .page #[0x1c0019001f001e0017001d095b0f00077f0f00167f1680095c000a23,0x1600201e00095c000a24,0x8020,0x2200200eff095c000a25,0x18030,0x30,0x8030,0x260025000d000c0024000f00000780000007800eff0f00095c008c1b,0x10030,0x2800271680095c008c1c,0x110027095b095c008c1d,0x18038,0x38,0x8038,0x2d002c00260025002b00280000078000000780167f1680095c008e33,0x10038]
private def page12 : Pages := .page #[0x540036011a011e003401010d6b0f0011f3128a167f0e580ad8009023,0x56012019160ad8009024,0x11c01200bef0ad8009025,0x12200560052002f0054003716c719161d4d1e000d6b05a4099400103b,0x3601230f00099400103c,0x4f0123040f099400103d,0x3010d0000007400740002630002,0x11000090058000000580002478002,0x1b010700050116010300070000042e000000ba18d10f000b3e00040b,0x11401280e170b3e00040d,0x109010e09b4070b02a8000247801a,0x12a003a0127012600a6011202a801db00580074108100b210ac010603,0x10a012b113410ac010604,0x5e012b000010ac010605,0x11c012100110109011a000c0bef0e3e095b09b411f307800af400081b,0x10e012e070b0af400081d]
private def page13 : Pages := .branch page11 page12
private def page14 : Pages := .page #[0x5009f00000d490d49000266800a,0x1b009500050073008a0007000004d40000019017a50f000afa00040b,0x9f00a10d490afa00040d,0x9c008d02ea107706c70004f4801a,0x9c003a00860085008d008c02ea01db00b200f8107701161082010603,0x6900a4118e1082010604,0x5e00a400001082010605,0x5007300110067009f000c00000190095b0a0e0d490780068800021b,0xa300a706c7068800021d,0xa3000c00a800070011007306c707800d4f0f00095b019008bc00860b,0x6700a90a0e08bc00860c,0xa0008700a60069008f003a0d4910901081118e0d4901db106801821b,0x9c00ab02ea106801821d,0x93009800a80007009100aa114113080d4f0f000a2501520a8a00880b,0x500ad00000a8a00880d,0xae009e001100670093000c0a890e7c095b0a0e114107800ad800081b]
private def page15 : Pages := .branch page13 page14
private def page16 : Pages := .page #[0x390057005f00400058003a095b155e0da712c802fd01db0e1801821b,0x5c006007380e1801821d,0x510026136a0000136a0002478032,0x11003f002a00510048004e095b0b4812b7136a040f01940688000633,0xc006307800688000634,0x26006300000688000635,0x2600640065000c002a003f000000f80687078012b70b48095c008c1b,0x510066136a095c008c1c,0x5005a00000a290a29000266800a,0x67000c0a0e0780118e000242001a,0x110065095b06870fe3000266801a,0x6700650a0e06870386000247801a,0x1100670003004200650044095b0a0e000001ec068702d20688000603,0xc006c07800688000604,0x65000c0009006d0011004206870780000000f8095b01ec095c008603,0x67006e0a0e095c008604]
private def page17 : Pages := .page #[0x10e01460009015f00110110070b076c00000060095b0058096c008603,0x109016009b4096c008604,0x301600000096c008605,0x149015c01620109014701460d1b0dce096b09b4120f076c0b2a00081b,0x14e016312640b2a00081c,0x10e0163070b0b2a00081d,0x162010901540159010e0156096b09b412c712fc070b0084073c000633,0x1640166073a073c000634,0x2601660000073c000635,0x1680164073b073a00001e]
private def page18 : Pages := .branch page16 page17
private def page19 : Pages := .page #[0xdf001900da00d100cf00ce0ac90f000ac90e5e1ce312cc0b3a000a23,0x1600e01e000b3a000a24,0xdc00e011b30b3a000a25,0x54003600dc00e1003400d10d6b0f0011b312c6167f0e5e0abc009023,0x5600e319160abc009024,0xd800050d9100000d910002ec800a,0x500e500000d910d91000266800a,0x1b00de000500c300d60007000004360000014c18c10f000b3a00040b,0xe500e70d910b3a00040d,0xe600d300a6006900d8003a0d91104c1081118e0d9101db107c01821b,0xb900e902e8107c01821d,0xdc00e100e5000700da00c311b312c60d910f000ac9014c0ace00880b,0x500eb00000ace00880d,0xec00e40011006700dc000c0acd0e5a095b0a0e11b307800ae800081b,0xc100ed06cd0ae800081d,0xe2001600e8001400df00de1ced1e0018cb1e000ac904360ace008a13]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .branch page15 page20
private def page22 : Pages := .branch page10 page21
private def page23 : Pages := .page #[0xf000e0f00095c008604,0x3000e0000095c008605,0x10010,0x18028,0x10,0x8010,0x28,0x8028,0x1700160015001400130012167f1e00167f1e00077f0780095c008a13,0x10028,0x1900180f00095c008a14,0x18010,0x1b00180000095c008a15,0x20,0x10020,0x18020]
private def page24 : Pages := .page #[0x109010f09b4095c008604,0x10b003a0086008500a600a502e601db00b200f81081010c1082010603,0x10a011111341082010604,0x500c30011010900f5000c0000014c095b09b40d930780070c00021b,0x10e0113070b070c00021d,0x10e000c01140007001100c3070b07800e170f00095b014c08fa00860b,0x109011509b408fa00860c,0xee00fe011400070105011611b512c20e170f000ad100ba0b0c00880b,0x5011700000b0c00880d,0x11801010011010900ee000c0b0b0e58095b09b411b507800ae800081b,0x10e0119070b0ae800081d,0x11a00fe010e000c0118010911f312c2070b07800b0b09b4029400881b,0x11011b095b029400881d,0x1080019011c010100ff00fe0ad10f000bef0e581cf312c20b76000a23,0x16011d1e000b76000a24,0x11a011d11f30b76000a25]
private def page25 : Pages := .branch page23 page24
private def page26 : Pages := .page #[0x79007b0071000700770073111d13740d0f0f00094b01900a2600880b,0x5009000000a2600880d,0x910083001100670079000c0a250eb8095b0a0e111d07800aba00081b,0x65009206870aba00081d,0x7c0016008a0014001c001a1ba91e0017a51e00095b05a40a2c008a13,0x1900940f000a2c008a14,0x1b009400000a2c008a15,0x96001900910083007c007b0a2b0f000a250eb81ba913740af8000a23,0x1600971e000af8000a24,0x93009711410af8000a25,0x8d0069003d007d008100801077118e12b71462031012351080018633,0x3a009a01db1080018634,0x62009a136a1080018635,0x54003600930098003400830d6b0f0011411308167f0eb80a9a009023,0x56009d19160a9a009024,0x8f00050d4900000d490002ec800a]
private def page27 : Pages := .branch page25 page26
private def page28 : Pages := .page #[0x4f00370026004e00310030040f05a4000001941c1314a40a96008e33,0x2f00501e000a96008e34,0x2a005012b70a96008e35,0x3400330052002f00380037167f1e001d4d1e00095b05a4095c00103b,0x4f0053040f095c00103d,0x4f00370054003600520033040f05a40d6b0f001d4d1e0004ea008e43,0x2f00551e0004ea008e44,0x4a0007065e0f00155e000242000a,0x4a000a065e095b02fd000247800a,0x5004a00030042000a00440000065e000001ec095b02d20a2a000203,0x9005900000a2a000205,0x110048095b040f0d6b000266801a,0x3f00480b48040f0738000247801a,0x5c003a00430046005b0045073801db01ec02d20d6b04be0da8010603,0x28000,0x5e005d00000da8010605]
private def page29 : Pages := .page #[0x139013b1267134e00e60002c80032,0x110109002a013b010e0150095b09b412b7134e070b00e606b4000633,0x1460151076c06b4000634,0x260152010e0146002a0109000000b8070b076c12b709b4096c008c1b,0x110153095b096c008c1d,0x13c002f0154013b004f01521d691e0012c7134e040f00b8043c000e33,0x141015504c0043c000e34,0x2601550000043c000e35,0x157014100260156013c013b043b04c0000000841d69134e0b04008e33,0x2f01581e000b04008e34,0x154015812c70b04008e35,0x14200360147014e013f013e0e4f0f00120f126417c50e180b48009023,0x56015b19160b48009024,0x149015b0d1b0b48009025,0x11010900030110010e010d095b09b400000058070b0074070c000603,0x146015e076c070c000604]
private def page30 : Pages := .branch page28 page29
private def page31 : Pages := .page #[0x54003600c900ce003400bb0d6b0f0011af12cc167f0e660ab8009023,0x5600d019160ab8009024,0xc500050d8d00000d8d0002ec800a,0xc30007014c0f00104c000242000a,0x500d200000d8d0d8d000266800a,0x1b00cb000500c300c00007000004480000014c189f0f000b3400040b,0xd200d50d8d0b3400040d,0xd400d300a6006900c5003a0d8d104c1081118e0d8d01db107a01821b,0xb900d702e8107a01821d,0xc900ce00d2000700c700c311af12cc0d8d0f000ab7014c0aca00880b,0x500d900000aca00880d,0xda00d10011006700c9000c0ac90e5e095b0a0e11af07800ae600081b,0xc100db06cd0ae600081d,0xcf001600d6001400cc00cb1ce31e0018c11e000ab704480aca008a13,0x1900dd0f000aca008a14,0x1b00dd00000aca008a15]
private def page32 : Pages := .branch page30 page31
private def page33 : Pages := .branch page27 page32
private def page34 : Pages := .page #[0x2f002e1e00095c008e34,0x2a002e12b7095c008e35,0x8040,0x10040,0x18040,0x3400330031002f0032002c167f1e001c131e00077f0780095c00103b,0x40,0x3600350f00095c00103c,0x2d00350000095c00103d,0x5000a0000095b095b000266800a,0x11000c095b078001db000263001a,0xd000c000900080011001000000780000005a4095b05a4095c008603,0x29003b0d24095c008604,0x2a002612b7000012b70002668032,0x260025000d000c002a0029000007800000078012b70d24095c008c1b,0x30003e14a4095c008c1c]
private def page35 : Pages := .page #[0x12f011e010e000c011c010911ff128a070b07800bef09b4036c00881b,0x110130095b036c00881d,0x11f001601290014010801071d691e0019551e000ad1042e0b0c008a13,0x1901320f000b0c008a14,0x1b013200000b0c008a15,0x134001901310121011f011e0b0b0f000cc70e3e1d69128a0b90000a23,0x1601351e000b90000a24,0x12f013511ff0b90000a25,0x12d010a003d007d012a00b810ab113412b7146202a8125d108c018633,0x3a013801db108c018634,0x4f01240026006400520051040f056c000000f81d4d136a0ab2008e33,0x2f013a1e000ab2008e34,0x2a013a12b70ab2008e35,0x1250036012f0136012201210da30f0011ff127016c70e3e0afe009023,0x56013d19160afe009024,0x131013d0cc70afe009025]
private def page36 : Pages := .branch page34 page35
private def page37 : Pages := .page #[0xa300af06c70ad800081d,0x99001600a20014009600951c391e0018431e000a2b04d40a88008a13,0x1900b10f000a88008a14,0x1b00b100000a88008a15,0xb3001900ae009e009900980a870f000a890e7c1c3913080b22000a23,0x1600b41e000b22000a24,0xb000b4119f0b22000a25,0xa60069003d007d009c009b1081118e12b7146202ea125b1082018633,0x3a00b701db1082018634,0x6200b7136a1082018635,0x54003600b000b50034009e0d6b0f00119f12de167f0e7c0ab0009023,0x5600ba19160ab0009024,0xac00050d7d00000d7d0002ec800a,0xaa000701520f001052000242000a,0x500bc00000d7d0d7d000266800a,0x1b00b2000500aa00a20007000004780000015218430f000b2200040b]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .page #[0x5004a00110067005a000c0000065e095b0a0e0a290780068800021b,0x6500700687068800021d,0x65000c007100070011004a068707800d0f0f00095b065e087e00860b,0x6700720a0e087e00860c,0x680057006a00690061003a0a29155e0fe3118e06df01db0f4201821b,0x6b007403860f4201821d,0x22002100710007001f00730eff14a40d0f0f00077f0190094c00880b,0x500760000094c00880d,0x77001e001100670022000c094b0f00095b0a0e0eff07800a9600081b,0x65007806870a9600081d,0x1c00190077001e00230021095b0f00094b0f00185b14a40a8c000a23,0x16007a1e000a8c000a24,0x79007a111d0a8c000a25,0x510064136a00f814620002420032,0x2a006412b700f811bf0002630032,0x6a0069003d007d006b007e0fe3118e12b71462038611bf105a018633]
private def page40 : Pages := .page #[0x1900ef0f000ace008a14,0x1b00ef00000ace008a15,0xf1001900ec00e400e200e10acd0f000acd0e5a1ced12c60b3c000a23,0x1600f21e000b3c000a24,0xee00f211b50b3c000a25,0xea00050d9300000d930002ec800a,0x1b00f0000500c300e80007000004320000014c18cb0f000b3c00040b,0xf500f60d930b3c00040d,0xee00f300f5000700ec00c311b512c40d930f000acd014c0ad000880b,0x500f800000ad000880d,0xf4001600f7001400f100f01cf11e0018cf1e000acd04320ad0008a13,0x1900fa0f000ad0008a14,0x1b00fa00000ad0008a15,0xfc001900f900e400f400f30acf0f000acf0e5a1cf112c40b3e000a23,0x1600fd1e000b3e000a24,0xee00fd11b50b3e000a25]
private def page41 : Pages := .branch page39 page40
private def page42 : Pages := .branch page38 page41
private def page43 : Pages := .branch page33 page42
private def page44 : Pages := .branch page22 page43
private def data1 : Reader 9 := page44.read (by decide)
private def assumptions1 : List (Fact 9) := [(.bound 0 (.pos .x) 361),(.bound 3 (.pos .y) 1242)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part1_240 : Segment initial assumptions1 data1 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part1_288 : Segment initial assumptions1 data1 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part1_336 : Segment initial assumptions1 data1 336 362 := segment_of_test 336 26 (by decide +kernel)
private theorem leaf1 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 0) (.pos .x) 361) (hl2 : Upper (p 3) (.pos .y) 1242) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=361) hs hd ?_ (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 part1_144)) (append_segment (append_segment part1_192 part1_240) (append_segment part1_288 part1_336))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page45 : Pages := .page #[0x54003600ee00fe003400e40d6b0f0011b512c2167f0e5a0abe009023,0x56010019160abe009024,0x1b00fb000500c300f70007000004300000014c18cf0f000b3e00040b,0xf501020d930b3e00040d,0xee00fe00f5000700f900c311b512c20d930f000acf014c0ad200880b,0x5010400000ad200880d,0xff00160103001400fc00fb1cf31e0018d11e000acf04300ad2008a13,0x1901060f000ad2008a14,0x1b010600000ad2008a15,0x9b5018019,0x10501010109006700ee000c0ad10e5809b50a0e11b507800b1000081b,0xc1010a06cd0b1000081d,0x10800190105010100ff00fe0ad10f000ad10e581cf312c20b3e000a23,0x10b010c11dd0b3e000a25,0x1090067002a005100c1006409b50a0e12b7136a06cd00f8070c000633,0xc010e0780070c000634]
private def page46 : Pages := .branch page0 page45
private def page47 : Pages := .branch page46 page3
private def page48 : Pages := .branch page5 page8
private def page49 : Pages := .branch page47 page48
private def page50 : Pages := .page #[0x16011f1e000b76000a24,0x11c011f121b0b76000a25,0x11e01010034011a011c00360c490e58167f177e121b0f000446000843,0x1200122128a0446000844,0x11801220e490446000845,0x1240120128f128a000026]
private def page51 : Pages := .branch page11 page50
private def page52 : Pages := .branch page51 page14
private def page53 : Pages := .branch page16 page19
private def page54 : Pages := .branch page52 page53
private def page55 : Pages := .branch page49 page54
private def page56 : Pages := .page #[0x26010e0000070c000635,0x26010f0110000c002a006700000074070b078012b70a0e095c008c1b,0x109011109b5095c008c1d,0x52002f01120051004f010f1d4d1e001311136a040f007404ee000e33,0x260113000004ee000e35,0x11400370026010f0052005104ed05a4000000741d4d136a0a96008e33,0x112011513110a96008e35,0x3400560116002f00540037167f19161da71e000d6b05a4095c00103b,0x114011704ed095c00103d,0x1140037011800360116005604ed05a40e490f001da719160682008e43,0x2f01191e000682008e44,0x105010101090067010b000c0ad10e5809b50a0e11dd07800b1000081b,0x110011b070b0b1000081d,0x11c00fe0110000c01050067121b12c2070b07800ad10a0e029400881b,0x109011d09b5029400881d,0x1080019011e0101010d00fe0ad10f000c490e581d1b12c20b76000a23]
private def page57 : Pages := .branch page23 page56
private def page58 : Pages := .branch page57 page26
private def page59 : Pages := .branch page28 page31
private def page60 : Pages := .branch page58 page59
private def page61 : Pages := .branch page34 page37
private def page62 : Pages := .branch page61 page41
private def page63 : Pages := .branch page60 page62
private def page64 : Pages := .branch page55 page63
private def data2 : Reader 9 := page64.read (by decide)
private def assumptions2 : List (Fact 9) := [(.bound 0 (.pos .x) 361),(.bound 3 (.neg .y) (-1243))]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part2_144 : Segment initial assumptions2 data2 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part2_192 : Segment initial assumptions2 data2 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part2_240 : Segment initial assumptions2 data2 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part2_288 : Segment initial assumptions2 data2 288 294 := segment_of_test 288 6 (by decide +kernel)
private theorem leaf2 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 0) (.pos .x) 361) (hr2 : Upper (p 3) (.neg .y) (-1243)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=293) hs hd ?_ (append_segment (append_segment part2_0 (append_segment part2_48 part2_96)) (append_segment (append_segment part2_144 part2_192) (append_segment part2_240 part2_288))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page65 : Pages := .page #[0x3f000c0b48078012c8000242001a,0xd000c000900080011003c00000780000005a4095b03c8095c008603,0x3f00410b48095c008604,0x42000901ec000001ec0002478002,0x2d3008001,0x5000400030042000a000800000780000001ec095b05a4095c000203,0x44004502d3095c000205,0xd000c00440008001100420000078002d305a4095b01ec0a96008603,0x3f00470b480a96008604,0x3004700000a96008605,0x22002100460007001f00040eff14a40c2f0f00077f0780088200880b,0x1e004a0f00088200880c,0x5004a0000088200880d,0x1c0019004c001e00230021095b0f0008810f00185b14a40a16000a23,0x16004d1e000a16000a24,0x22004d0eff0a16000a25]
private def page66 : Pages := .branch page0 page65
private def page67 : Pages := .page #[0x4f001600590014001c001a19151e0016ff1e00095b05a409bc008a13,0x1900600f0009bc008a14,0x1b0060000009bc008a15,0x620019005f001e004f004e09bb0f0009bb0f00191513ea0ac6000a23,0x1600631e000ac6000a24,0x2200630eff0ac6000a25,0x510030005c003f0054000c13f114a40aef0b4806870780070c000c1b,0x2500660780070c000c1c,0xd00660000070c000c1d,0x5005e0003005b0057005600000544000000580ce904ea0ac6000203,0x700690f000ac6000204,0x44006902d30ac6000205,0x3005b005c003f00440067000000580aef0b4802d30074041000001b,0x6a006c043a041000001c,0xd006c0000041000001d,0xd006d006e006a005c005b0000002a040f043a0aef00580b3a008603]
private def page68 : Pages := .branch page11 page67
private def page69 : Pages := .branch page66 page68
private def page70 : Pages := .page #[0x260025000d000c002a003f000007800000078012b70b48095c008c1b,0x4900500a95095c008c1d,0x5100300031002f0026003713f114a41c131e00000005a40688000c3b,0x25005207800688000c3c,0x2d005200000688000c3d,0x5004b00030048004600080000067e000000b20c2f05a40a16000203,0x700550f000a16000204,0x44005502d30a16000205,0x1b001a0005004b00150007000005a40000067e167f0f000a1600040b,0x5700580ce90a1600040d,0xd000c00440056004900480000078002d304ea0a9500b20af0008603,0x3f005a0b480af0008604,0x3005a00000af0008605,0x22004e00570007004c004b0eff13ea0ce90f000881067e09bc00880b,0x1e005d0f0009bc00880c,0x5005d000009bc00880d]
private def page71 : Pages := .branch page23 page70
private def page72 : Pages := .page #[0x3f006f0b480b3a008604,0x3006f00000b3a008605,0x220064006b0007005f005e0eff133a0d990f0009bb05440a9800880b,0x1e00720f000a9800880c,0x5007200000a9800880d,0x3007000050073006e00070000000e00000468040f0f000b2800000b,0x6a0075043a0b2800000c,0x6b00750d990b2800000d,0x77006a18c1043a000006]
private def page73 : Pages := .branch page34 page72
private def page74 : Pages := .branch page71 page73
private def page75 : Pages := .branch page69 page74
private def data3 : Reader 9 := page75.read (by decide)
private def assumptions3 : List (Fact 9) := [(.bound 0 (.neg .x) (-362))]
private theorem part3_0 : Segment initial assumptions3 data3 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part3_48 : Segment initial assumptions3 data3 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part3_96 : Segment initial assumptions3 data3 96 121 := segment_of_test 96 25 (by decide +kernel)
private theorem leaf3 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 0) (.neg .x) (-362)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions3) (read:=data3) (last:=120) hs hd ?_ (append_segment part3_0 (append_segment part3_48 part3_96)) (by decide +kernel)
  unfold assumptions3
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 9 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 0) .x 361 with hl1 | hr1
  · rcases alternatives (p 3) .y 1242 with hl2 | hr2
    · exact leaf1 p hs hd hl1 hl2
    · exact leaf2 p hs hd hl1 hr2
  · exact leaf3 p hs hd hr1
end CirclePackingQuarter.C0000000003010D0B

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C00000000030A0B0C
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 9 := ⟨#[⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩,⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x0,0x8008,0x10000,0x18000,0x10008,0x18008,0x5000400030002000100000000078000000780167f1680095c000203,0x8,0x700061e00095c000204,0x8000,0x900060eff095c000205,0x10,0x8018,0x10010,0x18010,0x10018]
private def page1 : Pages := .page #[0x1df01cc01ff01ca01ce01fd1221157a0b0b10ca001b0b0b0d5e018613,0x1d5020002500d5e018614,0x20100140b0d00000b0d0002c58012,0xd06010011,0x1d301a90202020301bf01be083b09ca0b0d0d0609e501ca0afe000613,0x1b502040bb00afe000614,0x14020400000afe000615,0x1f001e020601b501da01a9077f0f000afd0bb0131509ca0b3e008a1b,0x30020714a40b3e008a1c,0x1d30207083b0b3e008a1d,0x1d5020602500afd08ad0002c5801a,0x301d2020a020801d001b50000018e08ad096610d30bb0077200001b,0x9f020b129e077200001c,0x206020b0afd077200001d,0x206020c020d009f020a01d20afd0b2c126f129e08ad018e0942008603,0x208020e09660942008604]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0xf200fe00ff009f00ec00eb09b70bd01085129e07f901ec080a008603,0xf4010009e0080a008604,0x301000000080a008605,0xf900f800fb00fa00ef00ee106d148a11b115ba0fcd0294101c01801b,0xb70103129e101c01801c,0xfc01030028101c01801d,0x10200f4000e000d00f200f1080909e0077f0f0009b7022209c4000613,0xfe01060bd009c4000614,0x140106000009c4000615,0x1f001e010800fe00f500f4077f0f0009c30bd012bd09e00aca008a1b,0x30010914a40aca008a1c,0x102010908090aca008a1d,0x38002c001f001e00f70030095b0f00077f0f001c1914a4095c00902b,0x10b010c12d3095c00902d,0x101009f01d6129e14740002420002,0x300ff0000108510850002668002]
private def page4 : Pages := .branch page2 page3
private def page5 : Pages := .page #[0x10007e077f099a008a1d,0x38002c001f001e006d0030095b0f00077f0f001a3914a4095c00902b,0x8000811119095c00902d,0x79007203d812c6169e0002420002,0x30072000012c612c60002630002,0x79000903d80eff0b270002478002,0x5003d0003007900730072000003c8000003d81a3912c60b5c000203,0x700861e000b5c000204,0x900860eff0b5c000205,0x7f00770b0a0eb019ba000242001a,0x7f00150b0a095b01ae000247801a,0x300790010007f00090077000003d8077f0b0a0eff0eb004ae00001b,0x87008b12a404ae00001c,0x15008c0009008700100079095b0df60eff12a4077f03d80798008603,0x7f008d0b0a0798008604,0x3008d00000798008605]
private def page6 : Pages := .page #[0x171017f09ce0834008604,0x3017f00000834008605,0x1760175017a01790168016710bd1440120b15881049025e104401801b,0xb70182129e104401801c,0x17b0182000f104401801d,0x1810171016d000d016b016a083309ce0aaf0f0009dd01dc09e2000613,0x17d01850bb609e2000614,0x140185000009e2000615,0x1401860187017d016d0171000001d409e10bb60aaf09ce029400841b,0x18101880833029400841d,0x17a017901780177017b016f120b15880aaf10dc000f0a970d08018613,0x183018a025a0d08018614,0x1f001e0187017d01720171077f0f0009e10bb6130309ce0ad8008a1b,0x30018c14a40ad8008a1c,0x181018c08330ad8008a1d,0x38002c001f001e01740030095b0f00077f0f001c5f14a4095c00902b]
private def page7 : Pages := .branch page5 page6
private def page8 : Pages := .branch page4 page7
private def page9 : Pages := .page #[0x3f00120b480f001a48000242001a,0x3f00150b48095b01ec000247801a,0x1500120009000800100002095b0f000eff14a4077f07800410008603,0x3f00420b480410008604,0x30018,0x38000,0x28000,0x460039003b0040004500440eff1c2410db1a48077f07800ca801801b,0x41004701ec0ca801801d,0x5003d00030043000a0008000003c800000738185b14a40994000203,0x700491e000994000204,0x900490eff0994000205,0x1500120009004a00100043095b0f000eff146c077f073804a0008603,0x3f004c0b4804a0008604,0x5003d0003004d004b004a000003c8000006a81893146c09fa000203,0x7004e1e0009fa000204]
private def page10 : Pages := .page #[0x13601330a8701ec089b0002630012,0x138012a09d20bc01592000242001a,0x12e0134082109d311f5000266801a,0x138013409d209d30001000247801a,0x3012d012e0138012b012a000001b2082109d210ab0bc006e200001b,0x9f0144129e06e200001c,0x134014409d306e200001d,0x13401450146009f012e012d09d30bbc10b5129e082101b20828008603,0x138014709d20828008604,0x3014700000828008605,0x13d013c014201410131013010ab145011f51592102b026c103c01801b,0xb7014a129e103c01801c,0x143014a0001103c01801d,0x14901380136000d01340133082709d20a870f0009d301ec09da000613,0x145014d0bbc09da000614,0x14014d000009da000615]
private def page11 : Pages := .branch page9 page10
private def page12 : Pages := .page #[0x300be000007ce008605,0xb600b500b900b800ac00ab0f251574113716e00ced049a0f1801801b,0xb700c1129e0f1801801c,0xba00c100760f1801801d,0xc000b1000e000d00af00ae07cd09fa077f0f00098303620998000613,0xbc00c40bf60998000614,0x1400c400000998000615,0x1f001e00c600bc00b200b1077f0f0009970bf6125d09fa0ab4008a1b,0x3000c714a40ab4008a1c,0xc000c707cd0ab4008a1d,0x38002c001f001e00b40030095b0f00077f0f001bb914a4095c00902b,0xc900ca1281095c00902d,0xbf009f022c129e14ca0002420002,0x300bd0000102b102b0002668002,0xc800bc09f00bf615e6000242001a,0xc000c607cd09971165000266801a]
private def page13 : Pages := .page #[0x1401be01bf01b501a501a9000001ca09e50bb00ad509ca02ae00841b,0x1b901c0083902ae00841d,0x1b201b101b001af01b301a7121b157e0ad510d000190ac90d2e018613,0x1bb01c202540d2e018614,0x1f001e01bf01b501aa01a9077f0f0009e50bb0131109ca0ada008a1b,0x1b901c408390ada008a1d,0x38002c001f001e01ac0030095b0f00077f0f001c6d14a4095c00902b,0x1c501c61313095c00902d,0x1b8009f0190129e142e0002420002,0x301b6000010d110d10002668002,0xd01be0f0001ca10ca0002420012,0x1c100140ae700000ae70002668012,0x1a901b509ca0bb0157a000242001a,0x1b901bf083909e5121f000266801a,0x1a901bf09ca09e5001b000247801a,0x301b801b901a901b601b500000190083909ca10d10bb006ee00001b]
private def page14 : Pages := .branch page12 page13
private def page15 : Pages := .branch page11 page14
private def page16 : Pages := .branch page8 page15
private def page17 : Pages := .page #[0x1f001e00150012001d000f077f0f00095b0f000eff0f00095c008a1b,0x10028,0x2100201680095c008a1c,0x100020077f095c008a1d,0x18030,0x30,0x8030,0x260025001800170024001a167f1e00167f1e000eff0f00095c008c23,0x10030,0x2800271680095c008c24,0x1c0027095b095c008c25,0x18040,0x40,0x8040,0x2d002c001f001e002b0021077f0f00077f0f00167f1680095c00902b,0x10040]
private def page18 : Pages := .page #[0x30011f14a40ad0008a1c,0x118011f08170ad0008a1d,0x38002c001f001e010d0030095b0f00077f0f001c2f14a4095c00902b,0x121012212e7095c00902d,0x117009f01c2129e14600002420002,0x301150000109910990002668002,0x120011409d40bc8159c000242001a,0x118011e081709cd11e5000266801a,0x120011e09d409cd0006000247801a,0x301170118012001150114000001c2081709d410990bc806de00001b,0x9f0129129e06de00001c,0x11e012909cd06de00001d,0x11e012a012b009f0118011709cd0bc010ab129e081701c20822008603,0x120012c09d40822008604,0x3012c00000822008605,0x125012401270126011b011a1099146011e5159c10110276103201801b]
private def page19 : Pages := .branch page17 page18
private def page20 : Pages := .page #[0x9009e0eff0b62000205,0x97008c0a8a0df61880000242001a,0x8f00950797096d1105000266801a,0x9700950a8a096d011c000247801a,0x3008e008f00970009008c0000037207970a8a0eff0df605b800001b,0x9f00a4129e05b800001c,0x9500a4096d05b800001d,0x9500a500a6009f008f008e096d0ce60f25129e0797037207b4008603,0x9700a70a8a07b4008604,0x300a7000007b4008605,0x46009b00a200a1009d00910eff1616110518800b8d05a60e0a01801b,0x9c00aa12a40e0a01801c,0xa300aa011c0e0a01801d,0xa90097000e000d0095009407b30a8a077f0f00096d04880984000613,0xa500ad0ce60984000614,0x1400ad00000984000615]
private def page21 : Pages := .page #[0x197019e0015104801801d,0x19d018d0189000d01870186083709cc0ac70f0009e101d409e4000613,0x19901a10bb409e4000614,0x1401a1000009e4000615,0x1401a201a301990189018d000001d009e30bb40ac709cc029e00841b,0x19d01a40837029e00841d,0x1960195019401930197018b121515820ac710d400150aad0d20018613,0x19f01a602560d20018614,0x1f001e01a30199018e018d077f0f0009e30bb4130b09cc0ada008a1b,0x3001a814a40ada008a1c,0x19d01a808370ada008a1d,0x38002c001f001e01900030095b0f00077f0f001c6714a4095c00902b,0x1aa01ab1311095c00902d,0x19c009f0194129e14320002420002,0x3019a000010cb10cb0002668002,0xd01a20f0001d010d00002420012]
private def page22 : Pages := .branch page20 page21
private def page23 : Pages := .branch page19 page22
private def page24 : Pages := .page #[0x9005e0eff0af4000205,0x300590010003f00090012000004e2077f0b480eff0f00041000001b,0x5f0061130c041000001c,0x1500620009005f00100059095b0efc0eff130c077f04e20712008603,0x3f00630b480712008604,0x46005c003b00400048005b0eff186210db1a480abb075e0ca801801b,0x5d006513800ca801801c,0x10003f000e000d00150013077f0b48077f0f00095b05a4095c000613,0x6200670efc095c000614,0x1f001e001500620023003f077f0f00095b0efc10db0b48095e008a1b,0x30006914a4095e008a1c,0x100069077f095e008a1d,0x38002c001f001e00310030095b0f00077f0f001a3714a4095c00902b,0x6b006c10dd095c00902d,0x64005f0436130c17420002420002,0x3005f0000130c130c0002630002]
private def page25 : Pages := .page #[0x301480149015501460145000001aa082709d010b50bbc06e400001b,0x9f0160129e06e400001c,0x14f016009d906e400001d,0x14f01610162009f0149014809d90bba10bd129e082701aa082e008603,0x155016309d0082e008604,0x301630000082e008605,0x15a0159015e015d014c014b10b514481201158c103d0262104001801b,0xb70166129e104001801c,0x15f01660009104001801d,0x16501550151000d014f014e082d09d00a9f0f0009d901e209de000613,0x16101690bba09de000614,0x140169000009de000615,0x14016a016b016101510155000001dc09dd0bba0a9f09d0028200841b,0x165016c082d028200841d,0x15e015d015c015b015f01531201158c0a9f10e200090a7b0cf6018613,0x167016e025e0cf6018614]
private def page26 : Pages := .branch page24 page25
private def page27 : Pages := .page #[0x38002c001f001e00cb0030095b0f00077f0f001bdd14a4095c00902b,0xdf00e012a3095c00902d,0xd5009f020a129e14a80002420002,0x300d30000104d104d0002668002,0xde00d209e60be815ce000242001a,0xd600dc07e509a9118f000266801a,0xde00dc09e609a9003c000247801a,0x300d500d600de00d300d20000020a07e509e6104d0be806c400001b,0x9f00e7129e06c400001c,0xdc00e709a906c400001d,0xdc00e800e9009f00d600d509a90bda106d129e07e5020a07fa008603,0xde00ea09e607fa008604,0x300ea000007fa008605,0xe300e200e500e400d900d8104d14a8118f15ce0f9d02a8100a01801b,0xb700ed129e100a01801c,0xe600ed003c100a01801d]
private def page28 : Pages := .page #[0x1df01cc01de01ca01ce01d81221157a0aef10ca001b0aef0d46018613,0x1d501e002500d46018614,0x1e100140af500000af50002c58012,0x1e200140af500000af50002668012,0x1df01cc01e301ca01ce01e11221157a0af510ca001b0af50d4c018613,0x1d501e402500d4c018614,0x1e500140afb00000afb0002c58012,0x1e600140afb00000afb0002668012,0x1df01cc01e701ca01ce01e51221157a0afb10ca001b0afb0d50018613,0x1d501e802500d50018614,0x1e900140aff00000aff0002c58012,0x1ea00140aff00000aff0002668012,0x1df01cc01eb01ca01ce01e91221157a0aff10ca001b0aff0d54018613,0x1d501ec02500d54018614,0x1ed00140b0300000b030002c58012,0x1ee00140b0300000b030002668012]
private def page29 : Pages := .branch page27 page28
private def page30 : Pages := .branch page26 page29
private def page31 : Pages := .branch page23 page30
private def page32 : Pages := .branch page16 page31
private def page33 : Pages := .page #[0x18018,0x10000f000e000d000c000b077f0f00077f0f00077f0780095c000613,0x18,0x1200110f00095c000614,0x8010,0x1400110000095c000615,0x18020,0x20,0x8020,0x180017000a000700160004167f1e00185b1e00077f0780095c00880b,0x10020,0x1a00190f00095c00880c,0x500190000095c00880d,0x18028,0x28,0x8028]
private def page34 : Pages := .page #[0x3020e00000942008605,0x2020203021002080014020c0b0d0d060941096600000b2c0b6400041b,0x205021100b20b6400041c,0x20602110afd0b6400041d,0x2130205166100b2000016]
private def page35 : Pages := .branch page33 page34
private def page36 : Pages := .page #[0x10a00fe09da0bd015aa000242001a,0x1020108080909c311cd000266801a,0x10a010809da09c30016000247801a,0x301010102010a00ff00fe000001d6080909da10850bd006d600001b,0x9f0113129e06d600001c,0x108011309c306d600001d,0x10801140115009f0102010109c30bc81099129e080901d60818008603,0x10a011609da0818008604,0x3011600000818008605,0x10f010e01110110010501041085147411cd15aa0ff30282102801801b,0xb70119129e102801801c,0x11201190016102801801d,0x118010a000e000d01080107081709da077f0f0009c3020c09ce000613,0x114011c0bc809ce000614,0x14011c000009ce000615,0x1f001e011e0114010b010a077f0f0009cd0bc812d309da0ad0008a1b]
private def page37 : Pages := .branch page35 page36
private def page38 : Pages := .page #[0x460083003b00890085007b0eff169e10db19ba0b2706600d2001801b,0x84009012c60d2001801c,0x8a009001ae0d2001801d,0x8f007f000e000d0015007d07970b0a077f0f00095b0554096e000613,0x8c00930df6096e000614,0x1400930000096e000615,0x1f001e0095008c0080007f077f0f00096d0df611190b0a0a1a008a1b,0x30009614a40a1a008a1c,0x8f009607970a1a008a1d,0x38002c001f001e00820030095b0f00077f0f001a7514a4095c00902b,0x98009911b1095c00902d,0x8e0087037212a416160002420002,0x30087000012a412a40002630002,0x8e000903720eff0b8d0002478002,0x5003d0003008e00880087000003c8000003721a5b12a40b62000203,0x7009e1e000b62000204]
private def page39 : Pages := .page #[0x18e018f130b095c00902d,0x180009f019a129e14380002420002,0x3017e000010c510c50002668002,0xd01860f0001d410d40002420012,0x18900140ac700000ac70002668012,0x18d017d09cc0bb61582000242001a,0x1810187083309e11215000266801a,0x18d018709cc09e10015000247801a,0x301800181018d017e017d0000019a083309cc10c50bb606ea00001b,0x9f0198129e06ea00001c,0x187019809e106ea00001d,0x1870199019a009f0181018009e10bb410cb129e0833019a0838008603,0x18d019b09cc0838008604,0x3019b00000838008605,0x1920191019601950184018310c51438121515821053025a104801801b,0xb7019e129e104801801c]
private def page40 : Pages := .branch page38 page39
private def page41 : Pages := .branch page37 page40
private def page42 : Pages := .page #[0x9004e0eff09fa000205,0x1500120009004f0010004d095b0f000eff1406077f06a8057c008603,0x3f00510b48057c008604,0x52004f05cc140619d20002420002,0x3004f0000140614060002630002,0x5003d000300520050004f000003c8000005cc18f914060a80000203,0x700551e000a80000204,0x900550eff0a80000205,0x1500120009005600100052095b0f000eff1380077f05cc0666008603,0x3f00580b480666008604,0x460053003b0040004800440eff19d210db1a480abb07800ca801801b,0x54005a14060ca801801c,0x59005604e2138018620002420002,0x300560000138013800002630002,0x5003d0003005900570056000003c8000004e2197f13800af4000203,0x7005e1e000af4000204]
private def page43 : Pages := .page #[0x14014e014f014501360138000001e209d90bbc0a8709d2027800841b,0x14901500827027800841d,0x1420141013f013e0143014011f515920a8710ec0001089b0cde018613,0x14b015202620cde018614,0x1f001e014f014501390138077f0f0009d90bbc12f309d20ad4008a1b,0x30015414a40ad4008a1c,0x149015408270ad4008a1d,0x38002c001f001e013b0030095b0f00077f0f001c4f14a4095c00902b,0x156015712fb095c00902d,0x148009f01aa129e14480002420002,0x30146000010b510b50002668002,0xd014e0f0001e210e20002420012,0x15100140a9f00000a9f0002668012,0x155014509d00bbc158c000242001a,0x149014f082709d91201000266801a,0x155014f09d009d90009000247801a]
private def page44 : Pages := .branch page42 page43
private def page45 : Pages := .page #[0xc800c609f009970058000247801a,0x300bf00c000c800bd00bc0000022c07cd09f0102b0bf606b600001b,0x9f00d1129e06b600001c,0xc600d1099706b600001d,0xc600d200d3009f00c000bf09970be8104d129e07cd022c07e6008603,0xc800d409f007e6008604,0x300d4000007e6008605,0xcd00cc00cf00ce00c300c2102b14ca116515e60ea103860ff601801b,0xb700d7129e0ff601801c,0xd000d700580ff601801d,0xd600c8000e000d00c600c507e509f0077f0f000997025e09aa000613,0xd200da0be809aa000614,0x1400da000009aa000615,0x1f001e00dc00d200c900c8077f0f0009a90be8128109f00abe008a1b,0x3000dd14a40abe008a1c,0xd600dd07e50abe008a1d]
private def page46 : Pages := .page #[0x1bf01cf09e506ee00001d,0x1bf01b501d0009f01b901b809e50bb010d3129e08390190083c008603,0x1a901d109ca083c008604,0x301d10000083c008605,0x1c901c801cd01cc01bc01bb10d1142e121f157a10630254104e01801b,0xb701d4129e104e01801c,0x1ce01d4001b104e01801d,0x1cd01cc01cb01ca01ce01c3121f157a0ae710ca001b0ad90d40018613,0x1d501d702500d40018614,0x1f001e01bf01b501c501a9077f0f0009e50bb0131309ca0ada008a1b,0x1d301d9083b0ada008a1d,0x38002c001f001e01c70030095b0f00077f0f001c6f14a4095c00902b,0x1da01db1315095c00902d,0x1d800140aef00000aef0002c58012,0x1dd00140aef00000aef0002668012,0x1d301bf083b09e51221000266801a]
private def page47 : Pages := .branch page45 page46
private def page48 : Pages := .branch page44 page47
private def page49 : Pages := .branch page41 page48
private def page50 : Pages := .page #[0x2f002e1e00095c00902c,0x23002e10db095c00902d,0x38,0x10038,0x18038,0x31002f00340033002d00321a371e00167f1e00077f0780095c00103b,0x2c00350f00095c00103c,0x8038,0x3700350000095c00103d,0x20008078014a41c240002420002,0x30008000014a414a40002630002,0x100015077f095b10db000266801a,0x180017000a0007001c001b167f1e00185b1e00095b05a4095c00880b,0x29003c0d24095c00880c,0x1f001e0015001200230022077f0f00095b0f0010db0d24095c008a1b,0x30003e14a4095c008a1c]
private def page51 : Pages := .page #[0xb7012f129e103201801c,0x128012f0006103201801d,0x12e0120000e000d011e011d082109d4077f0f0009cd01fa09d4000613,0x12a01320bc009d4000614,0x140132000009d4000615,0x1401330134012a000e0120000001ec09d30bc0077f09d4026600841b,0x12e01350821026600841d,0x1f001e0134012a01210120077f0f0009d30bc012e709d40ad2008a1b,0x30013714a40ad2008a1c,0x12e013708210ad2008a1d,0x38002c001f001e01230030095b0f00077f0f001c4314a4095c00902b,0x139013a12f3095c00902d,0x12d009f01b2129e14500002420002,0x3012b000010ab10ab0002668002,0xd01330f0001ec10ec0002420012,0x13600140a8700000a870002668012]
private def page52 : Pages := .branch page50 page51
private def page53 : Pages := .page #[0x1f001e00af00a500980097077f0f0009830ce611b10a8a0aaa008a1b,0x3000b014a40aaa008a1c,0xa900b007b30aaa008a1d,0x38002c001f001e009a0030095b0f00077f0f001b0d14a4095c00902b,0xb200b3125d095c00902d,0xa8009f02d6129e15740002420002,0x300a600000f250f250002668002,0x3009f0000129e129e0002630002,0xb100a509fa0ce616e0000242001a,0xa900af07b309831137000266801a,0xb100af09fa09830076000247801a,0x300a800a900b100a600a5000002d607b309fa0f250ce606a800001b,0x9f00bb129e06a800001c,0xaf00bb098306a800001d,0xaf00bc00bd009f00a900a809830bf6102b129e07b302d607ce008603,0xb100be09fa07ce008604]
private def page54 : Pages := .page #[0x1a500140ad500000ad50002668012,0x1a9019909ca0bb4157e000242001a,0x19d01a3083709e3121b000266801a,0x1a901a309ca09e30019000247801a,0x3019c019d01a9019a019900000194083709ca10cb0bb406ee00001b,0x9f01b4129e06ee00001c,0x1a301b409e306ee00001d,0x1a301b501b6009f019d019c09e30bb010d1129e08370194083a008603,0x1a901b709ca083a008604,0x301b70000083a008605,0x1ae01ad01b201b101a0019f10cb1432121b157e105d0256104a01801b,0xb701ba129e104a01801c,0x1b301ba0019104a01801d,0x1b901a901a5000d01a301a2083909ca0ad50f0009e301d009e6000613,0x1b501bd0bb009e6000614,0x1401bd000009e6000615]
private def page55 : Pages := .branch page53 page54
private def page56 : Pages := .branch page52 page55
private def page57 : Pages := .page #[0x64000904360eff0ac90002478002,0x5003d000300640060005f000003c80000043619f3130c0b3a000203,0x700711e000b3a000204,0x900710eff0b3a000205,0x6a00620b460efc1a42000242001a,0x6a00150b46095b01ea000247801a,0x300640010006a0009006200000436077f0b460eff0efc041600001b,0x72007612c6041600001c,0x1500770009007200100064095b0eb00eff12c6077f0436076e008603,0x6a00780b46076e008604,0x46006e003b0074007000660eff174210db1a420ac906d80cac01801b,0x6f007a130c0cac01801c,0x10006a000e000d00150068077f0b46077f0f00095b05a0095c000613,0x77007c0eb0095c000614,0x1f001e00150077006b006a077f0f00095b0eb010dd0b46099a008a1b,0x30007e14a4099a008a1c]
private def page58 : Pages := .page #[0x1f001e016b016101560155077f0f0009dd0bba12fb09d00ad6008a1b,0x30017014a40ad6008a1c,0x1650170082d0ad6008a1d,0x38002c001f001e01580030095b0f00077f0f001c5714a4095c00902b,0x17201731303095c00902d,0x164009f01a2129e14400002420002,0x30162000010bd10bd0002668002,0xd016a0f0001dc10dc0002420012,0x16d00140aaf00000aaf0002668012,0x171016109ce0bba1588000242001a,0x165016b082d09dd120b000266801a,0x171016b09ce09dd000f000247801a,0x301640165017101620161000001a2082d09ce10bd0bba06e800001b,0x9f017c129e06e800001c,0x16b017c09dd06e800001d,0x16b017d017e009f0165016409dd0bb610c5129e082d01a20834008603]
private def page59 : Pages := .branch page57 page58
private def page60 : Pages := .page #[0xec00de000e000d00dc00db07f909e6077f0f0009a9023e09b8000613,0xe800f00bda09b8000614,0x1400f0000009b8000615,0x1f001e00f200e800df00de077f0f0009b70bda12a309e60ac4008a1b,0x3000f314a40ac4008a1c,0xec00f307f90ac4008a1d,0x38002c001f001e00e10030095b0f00077f0f001bff14a4095c00902b,0xf500f612bd095c00902d,0xeb009f01ec129e148a0002420002,0x300e90000106d106d0002668002,0xf400e809e00bda15ba000242001a,0xec00f207f909b711b1000266801a,0xf400f209e009b70028000247801a,0x300eb00ec00f400e900e8000001ec07f909e0106d0bda06ce00001b,0x9f00fd129e06ce00001c,0xf200fd09b706ce00001d]
private def page61 : Pages := .page #[0x1df01cc01ef01ca01ce01ed1221157a0b0310ca001b0b030d56018613,0x1d501f002500d56018614,0x1f100140b0500000b050002c58012,0x1f200140b0500000b050002668012,0x1df01cc01f301ca01ce01f11221157a0b0510ca001b0b050d58018613,0x1d501f402500d58018614,0x1f500140b0700000b070002c58012,0x1f600140b0700000b070002668012,0x1df01cc01f701ca01ce01f51221157a0b0710ca001b0b070d5a018613,0x1d501f802500d5a018614,0x1f900140b0900000b090002c58012,0x1fa00140b0900000b090002668012,0x1df01cc01fb01ca01ce01f91221157a0b0910ca001b0b090d5c018613,0x1d501fc02500d5c018614,0x1fd00140b0b00000b0b0002c58012,0x1fe00140b0b00000b0b0002668012]
private def page62 : Pages := .branch page60 page61
private def page63 : Pages := .branch page59 page62
private def page64 : Pages := .branch page56 page63
private def page65 : Pages := .branch page49 page64
private def page66 : Pages := .branch page32 page65
private def data1 : Reader 9 := page66.read (by decide)
private def assumptions1 : List (Fact 9) := [(.bound 2 (.pos .y) 1667)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part1_240 : Segment initial assumptions1 data1 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part1_288 : Segment initial assumptions1 data1 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part1_336 : Segment initial assumptions1 data1 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part1_384 : Segment initial assumptions1 data1 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part1_432 : Segment initial assumptions1 data1 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part1_480 : Segment initial assumptions1 data1 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part1_528 : Segment initial assumptions1 data1 528 533 := segment_of_test 528 5 (by decide +kernel)
private theorem leaf1 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 2) (.pos .y) 1667) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=532) hs hd ?_ (append_segment (append_segment (append_segment part1_0 (append_segment part1_48 part1_96)) (append_segment part1_144 (append_segment part1_192 part1_240))) (append_segment (append_segment part1_288 (append_segment part1_336 part1_384)) (append_segment part1_432 (append_segment part1_480 part1_528)))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
private def page67 : Pages := .page #[0x1df01cc01ff01ca01ce01fd1221157a0b0b10ca001b0b0b0d5e018613,0x1d5020002500d5e018614,0x20100140b0d00000b0d0002c58012,0xd07018011,0x1da00300203000d001f01be131514a40d070f00077f01ca0944000a13,0x14020400000944000a15,0x370036001401be0034000d000005a4000001ca167f0f000a96008e13,0x20302060d070a96008e15,0x38002c0205001e01dc0030095b0f0009430f001c7114a40a8800902b,0x2f02081e000a8800902c,0x1da020813150a8800902d,0x20a002f02070033003800361d9d1e00179d1e00095b05a40a2800103b,0x2c020b0f000a2800103c,0x37020b00000a2800103d,0x1da02090203000d020501be131513780d070f00094301ca0a1e000a13,0x14020e00000a1e000a15]
private def page68 : Pages := .branch page0 page67
private def page69 : Pages := .branch page68 page3
private def page70 : Pages := .branch page69 page7
private def page71 : Pages := .branch page70 page15
private def page72 : Pages := .branch page71 page31
private def page73 : Pages := .page #[0x1da020901d301a9020f01b513151378083b09ca0a1d0bb00432000a1b,0x1e02100f000432000a1c,0x1bf021009e50432000a1d,0x1da0209020a002f0212002c131513781d9d1e000e170f0004f8000a43,0x1e02130f0004f8000a44,0x20d02130a2704f8000a45,0x215001e0f1f0f0000002e]
private def page74 : Pages := .branch page33 page73
private def page75 : Pages := .branch page74 page36
private def page76 : Pages := .branch page75 page40
private def page77 : Pages := .branch page76 page48
private def page78 : Pages := .branch page77 page64
private def page79 : Pages := .branch page72 page78
private def data2 : Reader 9 := page79.read (by decide)
private def assumptions2 : List (Fact 9) := [(.bound 2 (.neg .y) (-1668))]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part2_144 : Segment initial assumptions2 data2 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part2_192 : Segment initial assumptions2 data2 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part2_240 : Segment initial assumptions2 data2 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part2_288 : Segment initial assumptions2 data2 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part2_336 : Segment initial assumptions2 data2 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part2_384 : Segment initial assumptions2 data2 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part2_432 : Segment initial assumptions2 data2 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part2_480 : Segment initial assumptions2 data2 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part2_528 : Segment initial assumptions2 data2 528 535 := segment_of_test 528 7 (by decide +kernel)
private theorem leaf2 (p : Fin 9 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 2) (.neg .y) (-1668)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=534) hs hd ?_ (append_segment (append_segment (append_segment part2_0 (append_segment part2_48 part2_96)) (append_segment part2_144 (append_segment part2_192 part2_240))) (append_segment (append_segment part2_288 (append_segment part2_336 part2_384)) (append_segment part2_432 (append_segment part2_480 part2_528)))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 9 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 2) .y 1667 with hl1 | hr1
  · exact leaf1 p hs hd hl1
  · exact leaf2 p hs hd hr1
end CirclePackingQuarter.C00000000030A0B0C

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000006090907
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v7 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v8 : Box := ⟨⟨1920,2880⟩,⟨2880,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v9 : Box := ⟨⟨0,484⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v10 : Box := ⟨⟨1198,1682⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v11 : Box := ⟨⟨2396,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v12 : Box := ⟨⟨0,960⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v13 : Box := ⟨⟨2880,3840⟩,⟨960,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v14 : Box := ⟨⟨0,960⟩,⟨2396,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v15 : Box := ⟨⟨2880,3840⟩,⟨2158,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v16 : Box := ⟨⟨960,1682⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v17 : Box := ⟨⟨2158,2880⟩,⟨2880,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v18 : Box := ⟨⟨0,480⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v19 : Box := ⟨⟨0,484⟩,⟨0,225⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v20 : Box := ⟨⟨1358,385⟩,⟨1457,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v21 : Box := ⟨⟨575,(-398)⟩,⟨2655,2777⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v22 : Box := ⟨⟨1551,1682⟩,⟨3718,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v23 : Box := ⟨⟨481,960⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v24 : Box := ⟨⟨0,202⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v25 : Box := ⟨⟨1399,1601⟩,⟨0,632⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v26 : Box := ⟨⟨2632,2880⟩,⟨0,735⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v27 : Box := ⟨⟨0,20⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v28 : Box := ⟨⟨1449,1469⟩,⟨0,507⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v29 : Box := ⟨⟨2839,2880⟩,⟨0,518⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v30 : Box := ⟨⟨2880,3840⟩,⟨1164,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v31 : Box := ⟨⟨4284,1469⟩,⟨0,507⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v32 : Box := ⟨⟨2839,24⟩,⟨0,518⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
def initial : Vector Box 9 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7,v8],rfl⟩
private def e1 : List (Edit 9) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 0 3 .y 1198,.pair 3 5 .y 1198,.pair 4 6 .y 1198,.pair 7 8 .x 1198,.pair 0 1 .x 1198,.pair 0 3 .y 1198]
private def s1 : Vector Box 9 := ⟨#[v9,v10,v11,v12,v13,v14,v15,v16,v17],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def b2 : Vector Box 9 := ⟨#[v9,v10,v11,v18,v13,v14,v15,v16,v17],rfl⟩
private theorem bc2 : lowerBranch s1 3 .x 480 = b2 := by decide +kernel
private def e3 : List (Edit 9) := [.pair 0 3 .y 1457,.pair 3 5 .x 575,.pair 3 5 .y 1198,.pair 5 7 .x 976,.pair 5 7 .y 1063,.pair 5 3 .x 783]
private def s3 : Vector Box 9 := ⟨#[v19,v10,v11,v20,v13,v21,v15,v22,v17],rfl⟩
private theorem c3 : e3.foldl (perform 1536) b2 = s3 := by decide +kernel
private theorem n2 : ¬ ∃ p : Fin 9 → Point, fits b2 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h3 := edits_sound h0 hd e3
  rw [c3] at h3
  have inv : ((s3[3]).span .x).hi < ((s3[3]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h3 3) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b4 : Vector Box 9 := ⟨#[v9,v10,v11,v23,v13,v14,v15,v16,v17],rfl⟩
private theorem bc4 : upperBranch s1 3 .x 480 = b4 := by decide +kernel
private def e5 : List (Edit 9) := [.pair 1 3 .y 956,.pair 0 1 .x 1353,.pair 1 2 .x 1198,.pair 2 4 .y 833,.pair 1 2 .x 1279,.pair 1 3 .y 1050,.pair 2 4 .y 947,.pair 0 1 .x 1399]
private def s5 : Vector Box 9 := ⟨#[v24,v25,v26,v23,v13,v14,v15,v16,v17],rfl⟩
private theorem c5 : e5.foldl (perform 1536) b4 = s5 := by decide +kernel
private def e6 : List (Edit 9) := [.pair 1 2 .x 1348,.pair 1 3 .y 1119,.pair 2 4 .y 1078,.pair 0 1 .x 1428,.pair 1 2 .x 1411,.pair 1 3 .y 1175,.pair 2 4 .y 1164,.pair 0 1 .x 1449]
private def s6 : Vector Box 9 := ⟨#[v27,v28,v29,v23,v30,v14,v15,v16,v17],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def e7 : List (Edit 9) := [.pair 2 1 .x 1445]
private def s7 : Vector Box 9 := ⟨#[v27,v31,v32,v23,v30,v14,v15,v16,v17],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
private theorem n4 : ¬ ∃ p : Fin 9 → Point, fits b4 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h5 := edits_sound h0 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have inv : ((s7[1]).span .x).hi < ((s7[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h7 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
theorem impossible : ¬ ∃ p : Fin 9 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  rcases branch_choice h1 3 .x 480 with hb | hb
  · rw [bc2] at hb
    exact n2 ⟨p,hb,hd⟩
  · rw [bc4] at hb
    exact n4 ⟨p,hb,hd⟩
end CirclePackingQuarter.C0000000006090907

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids5565 : Vector (Fin 16) 9 := ⟨#[0,2,3,4,5,7,8,10,12],rfl⟩
theorem no5565 (b : BitVec 16) (h : Realizes b) : (b &&& 5565) ≠ 5565 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨false,false,false,0,0⟩ ids5565
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids56145 : Vector (Fin 16) 9 := ⟨#[12,14,15,8,9,11,4,6,0],rfl⟩
theorem no56145 (b : BitVec 16) (h : Realizes b) : (b &&& 56145) ≠ 56145 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨false,false,true,0,3⟩ ids56145
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids35547 : Vector (Fin 16) 9 := ⟨#[3,1,0,7,6,4,11,9,15],rfl⟩
theorem no35547 (b : BitVec 16) (h : Realizes b) : (b &&& 35547) ≠ 35547 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨false,true,false,3,0⟩ ids35547
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids48552 : Vector (Fin 16) 9 := ⟨#[15,13,12,11,10,8,7,5,3],rfl⟩
theorem no48552 (b : BitVec 16) (h : Realizes b) : (b &&& 48552) ≠ 48552 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨false,true,true,3,3⟩ ids48552
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids13615 : Vector (Fin 16) 9 := ⟨#[0,8,12,1,5,13,2,10,3],rfl⟩
theorem no13615 (b : BitVec 16) (h : Realizes b) : (b &&& 13615) ≠ 13615 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨true,false,false,0,0⟩ ids13615
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids62035 : Vector (Fin 16) 9 := ⟨#[12,4,0,13,9,1,14,6,15],rfl⟩
theorem no62035 (b : BitVec 16) (h : Realizes b) : (b &&& 62035) ≠ 62035 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨true,false,true,0,3⟩ ids62035
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids51791 : Vector (Fin 16) 9 := ⟨#[3,11,15,2,6,14,1,9,0],rfl⟩
theorem no51791 (b : BitVec 16) (h : Realizes b) : (b &&& 51791) ≠ 51791 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨true,true,false,3,0⟩ ids51791
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
private def ids62636 : Vector (Fin 16) 9 := ⟨#[15,7,3,14,10,2,13,5,12],rfl⟩
theorem no62636 (b : BitVec 16) (h : Realizes b) : (b &&& 62636) ≠ 62636 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001050B0D.initial)
    ⟨true,true,true,3,3⟩ ids62636
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001050B0D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids11219 : Vector (Fin 16) 9 := ⟨#[0,1,4,6,7,8,9,11,13],rfl⟩
theorem no11219 (b : BitVec 16) (h : Realizes b) : (b &&& 11219) ≠ 11219 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨false,false,false,0,0⟩ ids11219
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids15794 : Vector (Fin 16) 9 := ⟨#[12,13,8,10,11,4,5,7,1],rfl⟩
theorem no15794 (b : BitVec 16) (h : Realizes b) : (b &&& 15794) ≠ 15794 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨false,false,true,0,3⟩ ids15794
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids19900 : Vector (Fin 16) 9 := ⟨#[3,2,7,5,4,11,10,8,14],rfl⟩
theorem no19900 (b : BitVec 16) (h : Realizes b) : (b &&& 19900) ≠ 19900 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨false,true,false,3,0⟩ ids19900
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids52180 : Vector (Fin 16) 9 := ⟨#[15,14,11,9,8,7,6,4,2],rfl⟩
theorem no52180 (b : BitVec 16) (h : Realizes b) : (b &&& 52180) ≠ 52180 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨false,true,true,3,3⟩ ids52180
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids25303 : Vector (Fin 16) 9 := ⟨#[0,4,1,9,13,2,6,14,7],rfl⟩
theorem no25303 (b : BitVec 16) (h : Realizes b) : (b &&& 25303) ≠ 25303 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨true,false,false,0,0⟩ ids25303
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids32038 : Vector (Fin 16) 9 := ⟨#[12,8,13,5,1,14,10,2,11],rfl⟩
theorem no32038 (b : BitVec 16) (h : Realizes b) : (b &&& 32038) ≠ 32038 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨true,false,true,0,3⟩ ids32038
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids25790 : Vector (Fin 16) 9 := ⟨#[3,7,2,10,14,1,5,13,4],rfl⟩
theorem no25790 (b : BitVec 16) (h : Realizes b) : (b &&& 25790) ≠ 25790 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨true,true,false,3,0⟩ ids25790
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
private def ids60230 : Vector (Fin 16) 9 := ⟨#[15,11,14,6,2,13,9,1,8],rfl⟩
theorem no60230 (b : BitVec 16) (h : Realizes b) : (b &&& 60230) ≠ 60230 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020B0D03.initial)
    ⟨true,true,true,3,3⟩ ids60230
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020B0D03.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids11869 : Vector (Fin 16) 9 := ⟨#[0,2,3,4,6,9,10,11,13],rfl⟩
theorem no11869 (b : BitVec 16) (h : Realizes b) : (b &&& 11869) ≠ 11869 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨false,false,false,0,0⟩ ids11869
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids54754 : Vector (Fin 16) 9 := ⟨#[12,14,15,8,10,5,6,7,1],rfl⟩
theorem no54754 (b : BitVec 16) (h : Realizes b) : (b &&& 54754) ≠ 54754 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨false,false,true,0,3⟩ ids54754
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids18347 : Vector (Fin 16) 9 := ⟨#[3,1,0,7,5,10,9,8,14],rfl⟩
theorem no18347 (b : BitVec 16) (h : Realizes b) : (b &&& 18347) ≠ 18347 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨false,true,false,3,0⟩ ids18347
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids47732 : Vector (Fin 16) 9 := ⟨#[15,13,12,11,9,6,5,4,2],rfl⟩
theorem no47732 (b : BitVec 16) (h : Realizes b) : (b &&& 47732) ≠ 47732 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨false,true,true,3,3⟩ ids47732
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids22467 : Vector (Fin 16) 9 := ⟨#[0,8,12,1,9,6,10,14,7],rfl⟩
theorem no22467 (b : BitVec 16) (h : Realizes b) : (b &&& 22467) ≠ 22467 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨true,false,false,0,0⟩ ids22467
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids15477 : Vector (Fin 16) 9 := ⟨#[12,4,0,13,5,10,6,2,11],rfl⟩
theorem no15477 (b : BitVec 16) (h : Realizes b) : (b &&& 15477) ≠ 15477 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨true,false,true,0,3⟩ ids15477
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids44604 : Vector (Fin 16) 9 := ⟨#[3,11,15,2,10,5,9,13,4],rfl⟩
theorem no44604 (b : BitVec 16) (h : Realizes b) : (b &&& 44604) ≠ 44604 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨true,true,false,3,0⟩ ids44604
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
private def ids50154 : Vector (Fin 16) 9 := ⟨#[15,7,3,14,6,9,5,1,8],rfl⟩
theorem no50154 (b : BitVec 16) (h : Realizes b) : (b &&& 50154) ≠ 50154 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000020E050D.initial)
    ⟨true,true,true,3,3⟩ ids50154
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000020E050D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids12763 : Vector (Fin 16) 9 := ⟨#[0,1,3,4,6,7,8,12,13],rfl⟩
theorem no12763 (b : BitVec 16) (h : Realizes b) : (b &&& 12763) ≠ 12763 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨false,false,false,0,0⟩ ids12763
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids48403 : Vector (Fin 16) 9 := ⟨#[12,13,15,8,10,11,4,0,1],rfl⟩
theorem no48403 (b : BitVec 16) (h : Realizes b) : (b &&& 48403) ≠ 48403 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨false,false,true,0,3⟩ ids48403
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids51389 : Vector (Fin 16) 9 := ⟨#[3,2,0,7,5,4,11,15,14],rfl⟩
theorem no51389 (b : BitVec 16) (h : Realizes b) : (b &&& 51389) ≠ 51389 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨false,true,false,3,0⟩ ids51389
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids56204 : Vector (Fin 16) 9 := ⟨#[15,14,12,11,9,8,7,3,2],rfl⟩
theorem no56204 (b : BitVec 16) (h : Realizes b) : (b &&& 56204) ≠ 56204 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨false,true,true,3,3⟩ ids56204
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids12959 : Vector (Fin 16) 9 := ⟨#[0,4,12,1,9,13,2,3,7],rfl⟩
theorem no12959 (b : BitVec 16) (h : Realizes b) : (b &&& 12959) ≠ 12959 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨true,false,false,0,0⟩ ids12959
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids63779 : Vector (Fin 16) 9 := ⟨#[12,8,0,13,5,1,14,15,11],rfl⟩
theorem no63779 (b : BitVec 16) (h : Realizes b) : (b &&& 63779) ≠ 63779 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨true,false,true,0,3⟩ ids63779
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids50335 : Vector (Fin 16) 9 := ⟨#[3,7,15,2,10,14,1,0,4],rfl⟩
theorem no50335 (b : BitVec 16) (h : Realizes b) : (b &&& 50335) ≠ 50335 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨true,true,false,3,0⟩ ids50335
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
private def ids63820 : Vector (Fin 16) 9 := ⟨#[15,11,3,14,6,2,13,12,8],rfl⟩
theorem no63820 (b : BitVec 16) (h : Realizes b) : (b &&& 63820) ≠ 63820 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000003010D0B.initial)
    ⟨true,true,true,3,3⟩ ids63820
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000003010D0B.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids15036 : Vector (Fin 16) 9 := ⟨#[2,3,4,5,7,9,11,12,13],rfl⟩
theorem no15036 (b : BitVec 16) (h : Realizes b) : (b &&& 15036) ≠ 15036 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨false,false,false,0,0⟩ ids15036
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids52131 : Vector (Fin 16) 9 := ⟨#[14,15,8,9,11,5,7,0,1],rfl⟩
theorem no52131 (b : BitVec 16) (h : Realizes b) : (b &&& 52131) ≠ 52131 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨false,false,true,0,3⟩ ids52131
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids50643 : Vector (Fin 16) 9 := ⟨#[1,0,7,6,4,10,8,15,14],rfl⟩
theorem no50643 (b : BitVec 16) (h : Realizes b) : (b &&& 50643) ≠ 50643 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨false,true,false,3,0⟩ ids50643
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids15708 : Vector (Fin 16) 9 := ⟨#[13,12,11,10,8,6,4,3,2],rfl⟩
theorem no15708 (b : BitVec 16) (h : Realizes b) : (b &&& 15708) ≠ 15708 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨false,true,true,3,3⟩ ids15708
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids29162 : Vector (Fin 16) 9 := ⟨#[8,12,1,5,13,6,14,3,7],rfl⟩
theorem no29162 (b : BitVec 16) (h : Realizes b) : (b &&& 29162) ≠ 29162 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨true,false,false,0,0⟩ ids29162
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids44567 : Vector (Fin 16) 9 := ⟨#[4,0,13,9,1,10,2,15,11],rfl⟩
theorem no44567 (b : BitVec 16) (h : Realizes b) : (b &&& 44567) ≠ 44567 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨true,false,true,0,3⟩ ids44567
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids59509 : Vector (Fin 16) 9 := ⟨#[11,15,2,6,14,5,13,0,4],rfl⟩
theorem no59509 (b : BitVec 16) (h : Realizes b) : (b &&& 59509) ≠ 59509 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨true,true,false,3,0⟩ ids59509
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
private def ids22414 : Vector (Fin 16) 9 := ⟨#[7,3,14,10,2,9,1,12,8],rfl⟩
theorem no22414 (b : BitVec 16) (h : Realizes b) : (b &&& 22414) ≠ 22414 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000030A0B0C.initial)
    ⟨true,true,true,3,3⟩ ids22414
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000030A0B0C.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids27031 : Vector (Fin 16) 9 := ⟨#[0,1,2,4,7,8,11,13,14],rfl⟩
theorem no27031 (b : BitVec 16) (h : Realizes b) : (b &&& 27031) ≠ 27031 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000006090907.initial)
    ⟨false,false,false,0,0⟩ ids27031
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000006090907.impossible h
private def ids31126 : Vector (Fin 16) 9 := ⟨#[12,13,14,8,11,4,7,1,2],rfl⟩
theorem no31126 (b : BitVec 16) (h : Realizes b) : (b &&& 31126) ≠ 31126 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000006090907.initial)
    ⟨false,false,true,0,3⟩ ids31126
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000006090907.impossible h
private def ids27038 : Vector (Fin 16) 9 := ⟨#[3,2,1,7,4,11,8,14,13],rfl⟩
theorem no27038 (b : BitVec 16) (h : Realizes b) : (b &&& 27038) ≠ 27038 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000006090907.initial)
    ⟨false,true,false,3,0⟩ ids27038
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000006090907.impossible h
private def ids59798 : Vector (Fin 16) 9 := ⟨#[15,14,13,11,8,7,4,2,1],rfl⟩
theorem no59798 (b : BitVec 16) (h : Realizes b) : (b &&& 59798) ≠ 59798 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000006090907.initial)
    ⟨false,true,true,3,3⟩ ids59798
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000006090907.impossible h
end CirclePackingQuarterSmall

theorem solution (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 5565) ≠ 5565) ∧ ((b &&& 11219) ≠ 11219)) ∧ (((b &&& 11869) ≠ 11869) ∧ (((b &&& 12763) ≠ 12763) ∧ ((b &&& 12959) ≠ 12959)))) ∧ ((((b &&& 13615) ≠ 13615) ∧ (((b &&& 15036) ≠ 15036) ∧ ((b &&& 15477) ≠ 15477))) ∧ (((b &&& 15708) ≠ 15708) ∧ (((b &&& 15794) ≠ 15794) ∧ ((b &&& 18347) ≠ 18347))))) ∧ (((((b &&& 19900) ≠ 19900) ∧ ((b &&& 22414) ≠ 22414)) ∧ (((b &&& 22467) ≠ 22467) ∧ (((b &&& 25303) ≠ 25303) ∧ ((b &&& 25790) ≠ 25790)))) ∧ ((((b &&& 27031) ≠ 27031) ∧ (((b &&& 27038) ≠ 27038) ∧ ((b &&& 29162) ≠ 29162))) ∧ (((b &&& 31126) ≠ 31126) ∧ (((b &&& 32038) ≠ 32038) ∧ ((b &&& 35547) ≠ 35547)))))) ∧ ((((((b &&& 44567) ≠ 44567) ∧ ((b &&& 44604) ≠ 44604)) ∧ (((b &&& 47732) ≠ 47732) ∧ (((b &&& 48403) ≠ 48403) ∧ ((b &&& 48552) ≠ 48552)))) ∧ ((((b &&& 50154) ≠ 50154) ∧ (((b &&& 50335) ≠ 50335) ∧ ((b &&& 50643) ≠ 50643))) ∧ (((b &&& 51389) ≠ 51389) ∧ (((b &&& 51791) ≠ 51791) ∧ ((b &&& 52131) ≠ 52131))))) ∧ (((((b &&& 52180) ≠ 52180) ∧ ((b &&& 54754) ≠ 54754)) ∧ (((b &&& 56145) ≠ 56145) ∧ (((b &&& 56204) ≠ 56204) ∧ ((b &&& 59509) ≠ 59509)))) ∧ ((((b &&& 59798) ≠ 59798) ∧ (((b &&& 60230) ≠ 60230) ∧ ((b &&& 62035) ≠ 62035))) ∧ (((b &&& 62636) ≠ 62636) ∧ (((b &&& 63779) ≠ 63779) ∧ ((b &&& 63820) ≠ 63820))))))) := by
  exact ⟨⟨⟨⟨⟨CirclePackingQuarterSmall.no5565 b h,CirclePackingQuarterSmall.no11219 b h⟩,⟨CirclePackingQuarterSmall.no11869 b h,⟨CirclePackingQuarterSmall.no12763 b h,CirclePackingQuarterSmall.no12959 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no13615 b h,⟨CirclePackingQuarterSmall.no15036 b h,CirclePackingQuarterSmall.no15477 b h⟩⟩,⟨CirclePackingQuarterSmall.no15708 b h,⟨CirclePackingQuarterSmall.no15794 b h,CirclePackingQuarterSmall.no18347 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no19900 b h,CirclePackingQuarterSmall.no22414 b h⟩,⟨CirclePackingQuarterSmall.no22467 b h,⟨CirclePackingQuarterSmall.no25303 b h,CirclePackingQuarterSmall.no25790 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no27031 b h,⟨CirclePackingQuarterSmall.no27038 b h,CirclePackingQuarterSmall.no29162 b h⟩⟩,⟨CirclePackingQuarterSmall.no31126 b h,⟨CirclePackingQuarterSmall.no32038 b h,CirclePackingQuarterSmall.no35547 b h⟩⟩⟩⟩⟩,⟨⟨⟨⟨CirclePackingQuarterSmall.no44567 b h,CirclePackingQuarterSmall.no44604 b h⟩,⟨CirclePackingQuarterSmall.no47732 b h,⟨CirclePackingQuarterSmall.no48403 b h,CirclePackingQuarterSmall.no48552 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no50154 b h,⟨CirclePackingQuarterSmall.no50335 b h,CirclePackingQuarterSmall.no50643 b h⟩⟩,⟨CirclePackingQuarterSmall.no51389 b h,⟨CirclePackingQuarterSmall.no51791 b h,CirclePackingQuarterSmall.no52131 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no52180 b h,CirclePackingQuarterSmall.no54754 b h⟩,⟨CirclePackingQuarterSmall.no56145 b h,⟨CirclePackingQuarterSmall.no56204 b h,CirclePackingQuarterSmall.no59509 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no59798 b h,⟨CirclePackingQuarterSmall.no60230 b h,CirclePackingQuarterSmall.no62035 b h⟩⟩,⟨CirclePackingQuarterSmall.no62636 b h,⟨CirclePackingQuarterSmall.no63779 b h,CirclePackingQuarterSmall.no63820 b h⟩⟩⟩⟩⟩⟩
