-- Prove2me | solution 1 for CirclePackingConstants.quarter_mesh_eleven_cell_full_side_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:21:09.230369+00:00
-- url     : https://prove2.me/submissions/a1c93e28-2d94-4b12-adc5-f5c7f9f001f8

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
namespace CirclePackingQuarter.C00000000050B0D0B
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 11 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩,⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨1920,2880⟩,⟨2880,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x0,0x8008,0x10000,0x18000,0x10008,0x18008,0x5000400030002000100000000078000000780077f0780095c000203,0x8,0x700060f00095c000204,0x8000,0x900060000095c000205,0x18018,0x18,0x8018,0xd000c00090008000b000200000780000005a4077f0780095c008603,0x10018]
private def page1 : Pages := .page #[0xef00fe098d09aa008e25,0x100002c00fd003e00d300fa13371680131514a40b6b02ce0b80000e33,0x26010100000b80000e35,0xd8003300f8001600d600d516d71e001b4f1e0012d30d0809a000902b,0x360103168009a000902c,0xf50103099109a000902d,0x10500360100002c00d8002f133116801337168016d70f000b8800103b,0x10201060b7f0b8800103d,0xdd003d00fd003e00db00fa1c2f1e00131514a4045b02ce04f8001233,0x3a0108078004f8001234,0x260108000004f8001235,0x10a003a0026010900dd003e04f70780000002881c2f14a4095c009233,0xfd010b1315095c009235,0xe200de0100002c00e0002f176d1e00133716800fd10f00054000143b,0x102010d0b7f054000143d,0x10e00bb0102002f00e2002c10bf16800b7f0f00176d168004c600943b]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x500740003004d007200650000063c000001ec0a2903700a3e000203,0x9008000000a3e000205,0x77007900810007007500740f2d13580a3d0f0007a1063c07ce00880b,0x7c00820dc607ce00880c,0x50082000007ce00880d,0x84007c001100480077000c07cd0dc6095b0b480f2d07800b2600081b,0x5e0085040f0b2600081d,0x1c00370084007c007a0079095b0d2407cd0dc619d513580abe000a23,0x1600871e000abe000a24,0x8600870f350abe000a25,0x7f002f00860088007d007c0b330f000f351342105b0dc608e2008e23,0x2c008a168008e2008e24,0x84008a07cd08e2008e25,0x8c002c002a003e007f005b10af168012b714a40b3303700b52000e33,0x26008d00000b52000e35,0x500830003004d00810065000005f8000001ec0a3d03700a66000203]
private def page4 : Pages := .page #[0x17f015b017c0158014e014d09ef0c9c09df0ac410a906ce0bae00081b,0x1530180125c0bae00081c,0x179018005470bae00081d,0x154001601760014015101501c4d1e0017491e0009d902e409f0008a13,0x16001830ca209f0008a14,0x1b0183000009f0008a15,0x1850160017f015b0154015309ef0ca209ef0c9c1c4d125c0bb0000a23,0x1601861e000bb0000a24,0x182018610f50bb0000a25,0x17c01580159003e0179016509df0ac413a114a40547017a0548000633,0x181018906ae0548000634,0x26018a017901810159015800000166054706ae13a10ac409f6008c1b,0x3e018b14a409f6008c1c,0x17c018b09df09f6008c1d,0x16a002f01820187015c015b0c3b0f0010f5125013bd0c9c0a56008e23,0x16c018e160c0a56008e24]
private def page5 : Pages := .branch page3 page4
private def page6 : Pages := .branch page2 page5
private def page7 : Pages := .page #[0xd000c000900080011001000000780000005a4095b05a4095c008603,0x2900400d24095c008604,0x23001600150014001c001a185b1e00167f1e00095b05a4095c008a13,0x3700420d24095c008a14,0x1c0037001f001e00230021095b0d24077f0f00185b14a40a96000a23,0x1600441e000a96000a24,0x2200440eff0a96000a25,0x260030000d000c002a0029000005a40000078012b70d24095c008c1b,0x3e004714a4095c008c1c,0x2d002c002a003e003100300eff168012b714a4095b05a40a96000e33,0x2f00490f000a96000e34,0x26004900000a96000e35,0xd000c000900080011004100000780000005a4095b03c8095c008603,0x48004c0b48095c008604,0x4b002f00220045002d001e0a950f000eff136a0eff0f00081e008e23,0x2c004e1680081e008e24]
private def page8 : Pages := .page #[0x9013f00000b96000205,0x1b01220005011c01140007000003260000031e16fb0f000b9200040b,0x14001410b950b9200040d,0x11a012a0003011901170116099d0ae20000016804b70272050a000603,0x11f014306f8050a000604,0x901430000050a000605,0x145011f00090144011a0119050906f8000001ee099d016809c2008603,0x12a01460ae209c2008604,0x30146000009c2008605,0x120012501400007011d011c1045126e0b950f0009b7031e09da00880b,0x12d01490cb609da00880c,0x50149000009da00880d,0x14b012d0148012a0120011f09d90cb609c10ae2104506f80ba000081b,0x125014c126e0ba000081c,0x145014c05090ba000081d,0x126001601420014012301221bd71e0017271e0009b9032609da008a13]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .page #[0x900bf00000b34000205,0xb100b300c0000700af00ae0f6b12c60b330f0008eb0448094c00880b,0xb600c10d0e094c00880c,0x500c10000094c00880d,0xc300b60011004800b1000c094b0d0e095b0b480f6b07800b6a00081b,0xb300c412c60b6a00081c,0x5e00c4040f0b6a00081d,0x1c003700c300b600b400b3095b0d24094b0d0e1aa512c60b5c000a23,0x1600c71e000b5c000a24,0xc600c70f790b5c000a25,0x110048002a003e005e005b095b0b4812b714a4040f03700410000633,0xc500ca075c0410000634,0x2600cb005e00c5002a00480000034c040f075c12b70b480978008c1b,0x3e00cc14a40978008c1c,0x1100cc095b0978008c1d,0x9d002f00c600c800b700b60b610f000f7912a4125d0d0e098c008e23]
private def page11 : Pages := .page #[0x1ad01be09f50a1c008c1d,0x19a002f01b301ba0190018f0d5f0f001151122414450bb60b02008e23,0x19c01c115b00b02008e24,0x1b001c109ff0b02008e25,0x198003d01c0003e019601bd1d311e00141114a4065b00fe06b8001233,0x3a01c4078006b8001234,0x2601c4000006b8001235,0x1c6003a002601c50198003e06b70780000000c81d3114a4095c009233,0x1c001c71411095c009235,0x1c3019c01c8003d019a003a150115b01d6d1e000d5f078007ee000e4b,0x2f01c90f0007ee000e4c,0x1c601c906b707ee000e4d,0x1c601ca01cb002f01c8019c06b707120ea50f001d6d15b008ac00923b,0x3d01cc1e0008ac00923c,0x1c301cc150108ac00923d,0x1c301cd01a000de01cb01a2150115541c0d1e000ea5167c07ee000e53]
private def page12 : Pages := .branch page10 page11
private def page13 : Pages := .branch page9 page12
private def page14 : Pages := .branch page6 page13
private def page15 : Pages := .page #[0x1c0019001f001e0017001d095b0f00077f0f00167f1680095c000a23,0x1600201e00095c000a24,0x8020,0x2200200eff095c000a25,0x18030,0x30,0x8030,0x260025000d000c0024000f00000780000007800eff0f00095c008c1b,0x10030,0x2800271680095c008c1c,0x110027095b095c008c1d,0x8038,0x10038,0x18038,0x2d002c002a0028002b00250eff168012b71680077f0780095c000e33,0x38]
private def page16 : Pages := .page #[0x117011e04b70b8e00081d,0xf800160114001400f500f41b4f1e0016fb1e000991037609ba008a13,0x10401210ce009ba008a14,0x1b0121000009ba008a15,0x1230104011d00ff00f800f709b90ce009b70cd61b4f12860b92000a23,0x1601241e000b92000a24,0x120012410450b92000a25,0x11a00fc00fd003e01170109099d0b06131514a404b7028804b8000633,0x11f012706f804b8000634,0x2601280117011f00fd00fc0000024004b706f813150b0609c2008c1b,0x3e012914a409c2008c1c,0x11a0129099d09c2008c1d,0x102002f01200125010000ff0b7f0f001045126e13370cd609ca008e23,0x2c012c168009ca008e24,0x11d012c09b709ca008e25,0x12e002c012b003e0102012813811680135f14a40b7f02400b94000e33]
private def page17 : Pages := .branch page15 page16
private def page18 : Pages := .page #[0x950097009f0007009300920f4513200aa30f000813058a087a00880b,0x9a00a00d66087a00880c,0x500a00000087a00880d,0xa2009a001100480095000c08790d66095b0b480f4507800b4c00081b,0x5e00a3040f0b4c00081d,0x1c003700a2009a00980097095b0d2408790d661a2513200b0c000a23,0x1600a51e000b0c000a24,0xa400a50f5b0b0c000a25,0x9d002f00a400a6009b009a0b610f000f5b12f4112d0d66094c008e23,0x2c00a81680094c008e24,0xa200a80879094c008e25,0x500a10003004d009f0065000004ec000001ec0aa303700af0000203,0x900ab00000af0000205,0xa400a600ac000700a200a10f5b12f40aef0f00087904ec08ec00880b,0xa900ad0d3408ec00880c,0x500ad000008ec00880d]
private def page19 : Pages := .page #[0x190019f144507c800943d,0x193003601a000de017200bb14a716801c0d1e00189d16800784001053,0x3301a11e000784001054,0x19e01a114630784001055,0x5017e0003017b01740178000002ac000000e40ba501860bb2000203,0x901a400000bb2000205,0x1b01840005017e01760007000002b2000002ac17490f000bb000040b,0x1a501a60bb10bb000040d,0x17c018c0003017b0179017809df0aae000000e4054701860574000603,0x18101a806ae0574000604,0x901a800000574000605,0x1aa0181000901a9017c017b057306ae0000013a09df00e409f6008603,0x18c01ab0aae09f6008604,0x301ab000009f6008605,0x182018701a50007017f017e10f512500bb10f0009ef02ac0a0000880b,0x18f01ae0bb60a0000880c]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .branch page17 page20
private def page22 : Pages := .page #[0x2c005f16800894008e24,0x1f005f077f0894008e25,0x61002c002a003e0059005b1013168012b714a40b0703700b18000e33,0x26006200000b18000e35,0x1100480003004d005e0008095b0b48000001ec040f05a40410000603,0xc006407800410000604,0x5e000c000a000700110004040f0780095b0f00095b078004ea00860b,0x4800660b4804ea00860c,0x1f0060001100480022000c077f0dec095b0b480eff07800b1800081b,0x5e0068040f0b1800081d,0x1c0037001f006000460045095b0d24077f0dec1995136a0a96000a23,0x69006a0f270a96000a25,0x63002f00690045006100600b170f000f27136a10130dec08a2008e23,0x2c006c168008a2008e24,0x1f006c077f08a2008e25,0x6e002c002a003e0063005b1021168012b714a40b1703700b1e000e33]
private def page23 : Pages := .page #[0x36015f168009de00902c,0x151015f09d909de00902d,0x1610036015c002c0135002f13b7168013bd1680172f0f000baa00103b,0x15e01620ba50baa00103d,0x13a003d0159003e013801561cbb1e0013a114a4058f01c40606001233,0x3a016407800606001234,0x26016400000606001235,0x166003a00260165013a003e060507800000017a1cbb14a4095c009233,0x159016713a1095c009235,0x15c002c0168003d015e003a13bd16801cfd1e000ba507800636000e4b,0x166016906050636000e4d,0x166003a016a002f0168002c060507800c3b0f001cfd168007f400923b,0x3d016b1e0007f400923c,0x13e00de015c016c013c002f18751e0013bd160c11610f00063600143b,0x16a016d0c3b063600143d,0x16e00bb016a002f013e016c127116800c3b0f001875160c063200943b]
private def page24 : Pages := .branch page22 page23
private def page25 : Pages := .page #[0xd300df0b6b046600143d,0xe000bb00d3002f00be002c0fd116800b6b0f0016db1680049600943b,0xd100e112d7049600943d,0x500c20003004d00c00065000003c2000001ec0b3303700b64000203,0x900e300000b64000205,0x1b0043000500c200150007000003c8000003c2167f0f000b6200040b,0xe400e50b630b6200040d,0x1100cd0003004d005e0065095b0b2c000001ec040f0370045c000603,0xc500e7075c045c000604,0x900e70000045c000605,0xe900c5000900e80011004d045b075c00000300095b01ec0978008603,0xcd00ea0b2c0978008604,0x300ea00000978008605,0xc600c800e4000700c300c20f7912a40b630f00094b03c2098e00880b,0xd000ed0cf4098e00880c,0x500ed0000098e00880d]
private def page26 : Pages := .branch page24 page25
private def page27 : Pages := .branch page21 page26
private def page28 : Pages := .branch page14 page27
private def page29 : Pages := .page #[0xf000e0f00095c008604,0x3000e0000095c008605,0x10010,0x18028,0x10,0x8010,0x28,0x8028,0x1700160015001400130012167f1e00167f1e00077f0780095c008a13,0x10028,0x1900180f00095c008a14,0x18010,0x1b00180000095c008a15,0x20,0x10020,0x18020]
private def page30 : Pages := .page #[0x100010f133704c600943d,0x500ee000300eb00e400e800000366000001b40b6303000b80000203,0x9011100000b80000205,0x1b00f4000500ee00e60007000003760000036616c50f000b7c00040b,0x11201130b7f0b7c00040d,0xec00fc000300eb00e900e809770b06000001b4045b030004b8000603,0xf10115072a04b8000604,0x90115000004b8000605,0x11700f10009011600ec00eb04b7072a00000272097701b4099e008603,0xfc01180b06099e008604,0x301180000099e008605,0xf200f70112000700ef00ee0fd512860b7f0f00098d036609b800880b,0xff011b0cd609b800880c,0x5011b000009b800880d,0x11d00ff011a00fc00f200f109b70cd6099d0b060fd5072a0b8e00081b,0xf7011e12860b8e00081c]
private def page31 : Pages := .branch page29 page30
private def page32 : Pages := .page #[0x9008f00000a66000205,0x86008800900007008400830f3513420a650f0007cd05f8081400880b,0x8b00910d9e081400880c,0x500910000081400880d,0x93008b001100480086000c08130d9e095b0b480f3507800b3600081b,0x5e0094040f0b3600081d,0x1c00370093008b00890088095b0d2408130d9e19f313420ae0000a23,0x1600961e000ae0000a24,0x9500960f450ae0000a25,0x8e002f00950097008c008b0b510f000f45132010af0d9e091a008e23,0x2c00991680091a008e24,0x9300990813091a008e25,0x9b002c002a003e008e005b112d168012b714a40b5103700b62000e33,0x26009c00000b62000e35,0x500920003004d009000650000058a000001ec0a6503700aa4000203,0x9009e00000aa4000205]
private def page33 : Pages := .page #[0x17f018e09ef0a56008e25,0x17200330188001601610160189d1e001ca51e0013b70ca20ab800902b,0x36019116800ab800902c,0x185019109ef0ab800902d,0x168003d018d003e0166018a1cfd1e0013d514a406050166065c001233,0x3a01940780065c001234,0x2601940000065c001235,0x196003a002601950168003e065b0780000001241cfd14a4095c009233,0x18d019713d5095c009235,0x190016c0198003d016a003a1445160c1d311e000c3b07800704000e4b,0x1960199065b0704000e4d,0x196003a019a002f0198016c065b07800d5f0f001d31160c085000923b,0x3d019b1e00085000923c,0x17000de0190019c016e002f19ef1e00144515b012710f00070400143b,0x19a019d0d5f070400143d,0x19e00bb019a002f0170019c146316800d5f0f0019ef15b007c800943b]
private def page34 : Pages := .branch page32 page33
private def page35 : Pages := .branch page31 page34
private def page36 : Pages := .page #[0x1f004e077f081e008e25,0x50002c002a003e004b004a0f9d168012b714a40a95046a0ae4000e33,0x2f00510f000ae4000e34,0x26005100000ae4000e35,0x53002f002200450050004f0ae30f000eff136a0f9d0e620870008e23,0x2c005416800870008e24,0x1f0054077f0870008e25,0x56002c002a003e005300520fef168012b714a40ae3041c0b08000e33,0x2f00570f000b08000e34,0x26005700000b08000e35,0x3f003d002a003e003b00581c131e0012b714a4000003f80410001233,0x3a005a07800410001234,0x26005a00000410001235,0x110048002a003e000d005b095b0b4812b714a4000003700410000633,0x26005d00000410000635,0x59002f00220045005600550b070f000eff136a0fef0e100894008e23]
private def page37 : Pages := .page #[0x132014f0cbe09da008a14,0x1b014f000009da008a15,0x1510132014b012d0126012509d90cbe09d90cb61bd7126e0ba4000a23,0x1601521e000ba4000a24,0x14e015210a90ba4000a25,0x148012a012b003e0145013709c10ae2135f14a4050901f0050a000633,0x14d015506ce050a000634,0x2601560145014d012b012a000001c4050906ce135f0ae209e0008c1b,0x3e015714a409e0008c1c,0x148015709c109e0008c1d,0x130002f014e0153012e012d0b930f0010a9125c13810cb609e4008e23,0x2c015a168009e4008e24,0x14b015a09d909e4008e25,0x15c002c0159003e0130015613bd168013a114a40b9301c40ba6000e33,0x26015d00000ba6000e35,0x13500330154001601330132172f1e001c4d1e00137b0cbe09de00902b]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .page #[0x2c00cf1680098c008e24,0xc300cf094b098c008e25,0xd1002c00ce003e009d00cb12d7168012d314a40b61034c0b6c000e33,0x2600d200000b6c000e35,0xb9003300c900160038003716a31e001ad51e0012b70d24097800902b,0x3600d41680097800902c,0x1c00d4095b097800902d,0xd6003600d1002c00b9002f12d3168012d7168016a30f000b6c00103b,0xd300d70b6b0b6c00103d,0x3f003d00ce003e005c00cb1c131e0012d314a4040f034c045c001233,0x3a00d90780045c001234,0x2600d90000045c001235,0xdb003a002600da003f003e045b0780000003241c1314a4095c009233,0xce00dc12d3095c009235,0x10050,0xbe00de00d1002c00bc002f16db1e0012d716800eff0f00046600143b]
private def page40 : Pages := .page #[0x2f01cf0f0007ee000e54,0x19e01cf146307ee000e55,0x1d1002f1c510f0000003e]
private def page41 : Pages := .branch page39 page40
private def page42 : Pages := .branch page38 page41
private def page43 : Pages := .branch page35 page42
private def page44 : Pages := .page #[0x2f002e0f00095c000e34,0x26002e0000095c000e35,0x18040,0x40,0x8040,0x3400330023001600320019167f1e00185b1e000eff0f00095c00902b,0x10040,0x3600351680095c00902c,0x1c0035095b095c00902d,0x18048,0x48,0x8048,0x3b003a002600300039002800000780000005a4167f1680095c009233,0x10048,0x3d003c1e00095c009234,0x2a003c12b7095c009235]
private def page45 : Pages := .page #[0x26012f00000b94000e35,0x1070033012600160105010417071e001bd71e0013310ce009c200902b,0x360131168009c200902c,0x123013109b909c200902d,0x1330036012e002c0107002f137b16801381168017070f000b9c00103b,0x13001340b930b9c00103d,0x10c003d012b003e010a01281c711e00135f14a404f702400590001233,0x3a013607800590001234,0x26013600000590001235,0x138003a00260137010c003e058f0780000001f01c7114a4095c009233,0x12b0139135f095c009235,0x11000de012e002c010e002f17fd1e001381168010bf0f0005ce00143b,0x130013b0b9305ce00143d,0x13c00bb0130002f0110002c116116800b930f0017fd168004f400943b,0x12e013d138104f400943d,0x5011c00030119011201160000031e000001680b7f02720b96000203]
private def page46 : Pages := .branch page44 page45
private def page47 : Pages := .page #[0xaf00a90011004800a4000c08eb0d34095b0b480f5b07800b5c00081b,0x5e00b0040f0b5c00081d,0x1c003700af00a900a700a6095b0d2408eb0d341a6712f40b3a000a23,0x1600b21e000b3a000a24,0xb100b20f6b0b3a000a25,0x9d002f00b100b300aa00a90b610f000f6b12c611c50d340972008e23,0x2c00b516800972008e24,0xaf00b508eb0972008e25,0x38003600b7002c0034002f12b71680125d1680167f0f000b4200103b,0x9d00b80b610b4200103d,0x18050,0x50,0x8050,0xbc00bb009d002f00ba002c0eff16800b610f00167f1680047e00943b,0xb700bd125d047e00943d,0x500ae0003004d00ac006500000448000001ec0aef03700b34000203]
private def page48 : Pages := .page #[0x501ae00000a0000880d,0x1b0018f01ad018c0182018109ff0bb609f50aae10f506ae0bde00081b,0x18701b112500bde00081c,0x1aa01b105730bde00081d,0x1850192001b01840188001409ef0bc8000002b21ca51e00023c000a13,0x1601b41e00023c000a14,0x188001601a701b5018501841ca51e0017611bc409ef02b20a00008a13,0x19201b60bc80a00008a14,0x1b01b600000a00008a15,0x1b8019201b0018f0188018709ff0bc809ff0bb61ca512500bdc000a23,0x1601b91e000bdc000a24,0x1b301b911510bdc000a25,0x1ad018c018d003e01aa019509f50aae13d514a4057301240574000633,0x1b201bc06720574000634,0x2601bd01aa01b2018d018c000000fe0573067213d50aae0a1c008c1b,0x3e01be14a40a1c008c1c]
private def page49 : Pages := .branch page47 page48
private def page50 : Pages := .branch page46 page49
private def page51 : Pages := .page #[0x26006f00000b1e000e35,0x500670003004d000a00650000065e000001ec095b03700a2a000203,0x9007100000a2a000205,0x69004500720007001f00670f27136a0a290f00077f065e07a200880b,0x6d00730dde07a200880c,0x50073000007a200880d,0x75006d001100480069000c07a10dde095b0b480f2707800b1e00081b,0x5e0076040f0b1e00081d,0x1c00370075006d006b0045095b0d2407a10dde19bd136a0aa8000a23,0x1600781e000aa8000a24,0x7700780f2d0aa8000a25,0x70002f00770079006e006d0b1d0f000f2d135810210dde08ba008e23,0x2c007b168008ba008e24,0x75007b07a108ba008e25,0x7d002c002a003e0070005b105b168012b714a40b1d03700b34000e33,0x26007e00000b34000e35]
private def page52 : Pages := .page #[0x15c016f13bd063200943d,0x1610036017000de016300bb13b7168019ef1e00174f1680062c001053,0x16e01711271062c001055,0x5014a0003014701400144000002dc000001200b9501ee0ba6000203,0x9017300000ba6000205,0x1b01500005014a01420007000002e4000002dc17270f000ba400040b,0x17401750ba50ba400040d,0x1480158000301470145014409c10ac400000120050901ee0548000603,0x14d017706ce0548000604,0x9017700000548000605,0x179014d0009017801480147054706ce0000018609c1012009e0008603,0x158017a0ac409e0008604,0x3017a000009e0008605,0x14e015301740007014b014a10a9125c0ba50f0009d902dc09f000880b,0x15b017d0c9c09f000880c,0x5017d000009f000880d]
private def page53 : Pages := .branch page51 page52
private def page54 : Pages := .page #[0xef00d000ec00cd00c600c5098d0cf409770b2c0f79075c0b7a00081b,0xc800f012a40b7a00081c,0xe900f0045b0b7a00081d,0xc9001600e60014001c00431ad51e0016c51e00095b03c80992008a13,0xd500f30d080992008a14,0x1b00f300000992008a15,0xf500d500ef00d000c900c809910d08098d0cf41ad512a40b7a000a23,0x1600f61e000b7a000a24,0xf200f60fd50b7a000a25,0xec00cd00ce003e00e900da09770b2c12d314a4045b0324045c000633,0xf100f9072a045c000634,0x2600fa00e900f100ce00cd000002ce045b072a12d30b2c099e008c1b,0x3e00fb14a4099e008c1c,0xec00fb0977099e008c1d,0xd3002f00f200f700d100d00b6b0f000fd5128612d70cf409aa008e23,0x2c00fe168009aa008e24]
private def page55 : Pages := .branch page53 page54
private def page56 : Pages := .branch page50 page55
private def page57 : Pages := .branch page43 page56
private def page58 : Pages := .branch page28 page57
private def data1 : Reader 11 := page58.read (by decide)
private def assumptions1 : List (Fact 11) := []
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part1_240 : Segment initial assumptions1 data1 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part1_288 : Segment initial assumptions1 data1 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part1_336 : Segment initial assumptions1 data1 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part1_384 : Segment initial assumptions1 data1 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part1_432 : Segment initial assumptions1 data1 432 467 := segment_of_test 432 35 (by decide +kernel)
private theorem leaf1 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p)  : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=466) hs hd ?_ (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 (append_segment part1_144 part1_192))) (append_segment (append_segment part1_240 part1_288) (append_segment part1_336 (append_segment part1_384 part1_432)))) (by decide +kernel)
  unfold assumptions1
  simp
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  exact leaf1 p hs hd
end CirclePackingQuarter.C00000000050B0D0B

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C000000000B050D0D
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 11 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩,⟨⟨2880,3840⟩,⟨2880,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x8,0x8010,0x10008,0x18008,0x10010,0x18010,0x5000400030002000100000000078000000780167f1680095c00040b,0x10,0x700061e00095c00040c,0x8008,0x900060eff095c00040d,0x10000,0x18018,0x0,0x8000,0x18]
private def page1 : Pages := .page #[0x1e501d401322a2514790004f4803a,0x1e501f001322b4016380004f1003a,0x1d101ed156f159a002a000263003a,0x20001ed001801f501d101d01479159a0eff1032156f0c5a0a04008e23,0x201020316380a04008e24,0x8e02030b750a04008e25,0x1e5020201ff01f601d401d30132002a02e304bc2a251ba80fe2010e23,0x1f002062b400fe2010e24,0xc002061a750fe2010e25,0x20001ed0095001e020500211479159a1a751e0015790f00074a008e2b,0x20102091638074a008e2c,0x3901e71e0001541f540002420042,0x1fc01de01d6020b01d901d81a051b981cb91f540dfc1be1101a018c43,0x1fe020c0c23101a018c44,0x110020c1e00101a018c45,0x1e401df109b29ab1d230004d5804a]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0xe400ff15f404ae000e24,0x9e00e40018010000d000cf13ad15f40eff1146151b0cda09c6008e23,0x320101168009c6008e24,0x8e01010b7509c6008e25,0xcb00fe00f100f000d300d202d200d8022505fa28d31dd20e7e010e23,0xe901042c0c0e7e010e24,0xc001041a750e7e010e25,0x3900d51e00020c200c0002420042,0xd800371cad00001cad0002668042,0xd800d51cad020c1aa10002630042,0xfd003a00d8003900fb00d5135714a41cad1e00057f020c0580000c43,0x28010a07800580000c44,0x37010b00fb002800d8003a00000200057f07801cad14a4095c009033,0xfd010c1357095c009035,0xf600520108010700f8010918c51c241cad200c0f301aa10f50018c43,0xf7010e0bd10f50018c44]
private def page4 : Pages := .page #[0x5b02fd1e001d65009a0002478052,0x2fe005b02e202de02fd02ae1d651e00158d160a1d651584088400143b,0x5f03011e00088400143c,0x30002ff02fc02df02b102b0009a009a00c000013b652b2010e801143b,0xb403033c0010e801143c,0x2e503032aa110e801143d,0x302ca001402c002b602b500000084000000d2106506920bf8000203,0x2b8030612760bf8000204,0x2be030605190bf8000205,0x502cd000302ca02b902b800000328000000841bef12760b9200040b,0x703091e000b9200040c,0x308030911110b9200040d,0x2d802c10ab40a0700ac00028c001a,0x1402c002c102d502be030c000000d20a070a9c051900ac059600001b,0x10030d0000059600001d,0x10030c030e030702c102c0000000ac0595067e0a0700d20a16008603]
private def page5 : Pages := .branch page3 page4
private def page6 : Pages := .branch page2 page5
private def page7 : Pages := .page #[0x77007f14c905fc00943d,0x30069001400670009000d000001b6000001ec0eff07800bd8000203,0x63008112a40bd8000204,0x5006e000300690064006300000392000001b61a5b12a40b7400040b,0x700831e000b7400040c,0x900830eff0b7400040d,0x10006c000e00820015006700000740000006cc095b01ec098e008603,0x5400860b48098e008604,0x1400860000098e008605,0x3300740d2411e41f080002420022,0x6a00180b6d0eff1a6d0002668022,0x6a00740b6d11e406760002630022,0x18007400090084006a00690eff11e40eff128c0b6d01b60b7600880b,0x33008c0d240b7600880c,0x3008c00000b7600880d,0x8e0033008800540018006c0b750d24098d0b480eff07400b7200081b]
private def page8 : Pages := .page #[0x17c027e0a01097c008c1d,0x24b023b02680267023902380dd60c770b2208bd1a1b0b46102c010c1b,0x25102811b2a102c010c1c,0x1bc02810a01102c010c1d,0xc0024402830251023c023b1a751b321a2d1b2a03030c7710ee018833,0x2710284044610ee018834,0x24b02840dd610ee018835,0x257024501262a7514a70004f4803a,0x257026101262b2a16280004f1003a,0x242025f157f158a000a000263003a,0x287025f0018026f0242027014a7158a0eff0fbc157f0c160a0e008e23,0x274028a0b770a0e008e25,0x257028902860271024502440126000a031704462a751b321010010e23,0x261028c2b2a1010010e24,0xc0028c1a751010010e25,0x287025f0279001e028b024714a7158a1a891e0015850ebe0784008e2b]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .page #[0x14d008e1c7e0b75110800028c0022,0x8e01800b75110805920002630022,0x14a00180ca20eff025d0002478022,0x180180017500ba008e013a0eff11080ffd128a0b7501440b7600880b,0x14a01830ca20b7600880c,0x15701440e50198d059f0004f48032,0x1410028135b07800bdb0002630032,0x141003a017c00540185013e135b14a40a010b48059f01f8058c000c1b,0x2801870780058c000c1c,0x18500280010018801410054059f0780000001f4135b0b48095c008c1b,0x17c01890a01095c008c1d,0x15701860065017e014401430e500bdb0b480809198d0c920fc0010c1b,0x15c018b1c100fc0010c1c,0x178018b09ff0fc0010c1d,0xc0014d018d015c018201861a751c7e19bf1c10025d0bdb10bc018833,0x157018e0e5010bc018835]
private def page11 : Pages := .branch page9 page10
private def page12 : Pages := .branch page6 page11
private def page13 : Pages := .page #[0x48,0x40003f0f00095c001244,0x37003f0000095c001245,0x500220003001b000a0008000005a4000005a4185b14a40a9600040b,0x700431e000a9600040c,0x900430eff0a9600040d,0x10000f000e000d001500130000078000000780095b05a4095c008603,0x2c00460d24095c008604,0x3300180d240eff01db0002478022,0x18002500090044001c001b0eff136a0eff136a095b05a40b2600880b,0x3300490d240b2600880c,0x3004900000b2600880d,0x26001e004500070023002219951e0019951e00095b05a40b26008a13,0x21004c0f000b26008a14,0x5004c00000b26008a15,0x4e0021004b0033002600250b250f000b250d241995136a0b5c000a23]
private def page14 : Pages := .page #[0x23d02220018022c02050204149715900eff0fe815790c340a0a008e23,0x23e0240162e0a0a008e24,0x8e02400b750a0a008e25,0x21a023f023c022d02080207012a0016030304722a571b5e1000010e23,0x22502432b321000010e24,0xc002431a751000010e25,0x23d02220233001e0242020a149715901a7b1e00157f0eee0770008e2b,0x23e0246162e0770008e2c,0x39021c1e00013c1f3c0002420042,0x239021401d60248020e020d1a1b1b601cb91f3c0de61c3d102a018c43,0x23b02490c77102a018c44,0x11002491e00102a018c45,0x219021510bd29e71d530004d5804a,0x3d02171e000d2a2b2a000242004a,0x1b0021702340028024c02120bed0d2a060f07801d53147e09aa009233,0x3d024e1e0009aa009234]
private def page15 : Pages := .branch page13 page14
private def page16 : Pages := .page #[0x13f00280010013e00fd005405870780000001f813570b48095c008c1b,0x136014009ff095c008c1d,0x111013c00650131013b012f0eb00bd70b4807fb18d70d480f92010c1b,0x5201421c240f92010c1c,0x130014209fb0f92010c1d,0x103011c153b13db2917000266803a,0x1030126153b15d20096000263003a,0x1030032008e0102011c0100153b16800b750cba13db114604ae000e23,0x126014715d204ae000e24,0x11c0126001801480103010213db15d20eff1124153b0cba09de008e23,0x320149168009de008e24,0x8e01490b7509de008e25,0x11f0146013801370145010501c20096024505d029171d8e0f2c010e23,0x12b014c2baa0f2c010e24,0xc0014c1a750f2c010e25,0x3901211e0001fe1ffe0002420042]
private def page17 : Pages := .branch page15 page16
private def page18 : Pages := .page #[0x8e00180b750eff1a750002668022,0x8e009d0b7511a4062e0002630022,0xa000180d000eff01ff0002478022,0x18009d000900ba008e008d0eff11a40eff128a0b7501ae0b7600880b,0xa000c30d000b7600880c,0x8e00a000be0054001800900b750d0009f50b480eff06720b9a00081b,0x9d00c511a40b9a00081c,0x290028001000c600970054000007800000060a12e90b48095c008c1b,0xbe00c709f5095c008c1d,0xa1009e14f513ad28a3000266803a,0xa100af14f5161e0128000263003a,0x32009e168013ad02d2000247803a,0xa10032008e00a0009e009d14f516800b750d0013ad11a404ae000e23,0xaf00cc161e04ae000e24,0x9e00af001800cd00a100a013ad161e0eff117014f50d0009a6008e23,0x3200ce168009a6008e24]
private def page19 : Pages := .page #[0x27f02bf0ada0a08008604,0x1402bf00000a08008605,0x2b302b201bc0282026e02bb047307bc0a010afe043509050fa401801b,0x1bb02c2069c0fa401801c,0x2bc02c20ada0fa401801d,0x28d02741b1a0b770fa200028c0022,0x286028d03171b1a0c000004f10022,0x27400180b770eff1a770002668022,0x27402c50b770fa2042a0002630022,0x1802c502b602b8027402730eff0fa2106512760b77009e0b7c00880b,0x2c602c90c000b7c00880c,0x302c900000b7c00880d,0x279001e02b90007027702761a891e001bef1e000b7703460b7c008a13,0x29002cc0ea40b7c008a14,0x502cc00000b7c008a15,0x28502a00ca71afa07280004d00032]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .page #[0x6501be0b480ed001801d,0x199008e1c0a0b75109400028c0022,0x8e01c10b751094051e0002630022,0x19600180c860eff02790002478022,0x1801c1017500ba008e01840eff10940ffd128a0b75012c0b7600880b,0x19601c40c860b7600880c,0x18a0028135d07800bdd0002630032,0x1a101c6006501bf018d018c0e200bdd0b48083319bf0c500fe2010c1b,0x1a601c71bcc0fe2010c1c,0x1bc01c70a010fe2010c1d,0xc0019901c901a601c301c61a751c0a19e31bcc02790bdd10d2018833,0x1a101ca0e2010d2018835,0x1ad019a015029e5144b0004f4803a,0x1ad01b801502b5816540004f1003a,0x19701b5156315a80044000263003a,0x1cc01b5001801c101970196144b15a80eff109415630c8609fa008e23]
private def page22 : Pages := .branch page20 page21
private def page23 : Pages := .branch page17 page22
private def page24 : Pages := .branch page12 page23
private def page25 : Pages := .page #[0x1f001e000a0007001d0004167f1e00185b1e00077f0780095c008a13,0x10028,0x2100200f00095c008a14,0x500200000095c008a15,0x230021001c001a001f0017095b0f00095b0f00167f16800a96000a23,0x1e00241e000a96000a24,0x1800240eff0a96000a25,0x18030,0x30,0x8030,0x2900280010000f0027001200000780000007800eff0f00095c008c1b,0x10030,0x2b002a1680095c008c1c,0x15002a095b095c008c1d,0x18038,0x38]
private def page26 : Pages := .page #[0x5b021d1e001ce5011a0002478052,0x21e005b02050201021d01ed1ce51e00157916381ce5159a087000143b,0x5f02211e00087000143c,0x20002211479087000143d,0x220021f021a020201f101f0011a011a012a002a3ae52b4010ce01143b,0xb402243c0010ce01143c,0x20802242a5710ce01143d,0x1fb017c0b940a01019200028c001a,0x17c02270a010192086f000263001a,0x17001ba01bc01fb01f40228040f07e20a010b9403bd086f0f3201801b,0x1bb0229069c0f3201801c,0x6502290b480f3201801d,0x207008e1b5e0b750fe800028c0022,0x8e022c0b750fe804720002630022,0x18022c017500ba008e01f80eff0fe80ffd128a0b7500e40b7600880b,0x204022e0c340b7600880c]
private def page27 : Pages := .branch page25 page26
private def page28 : Pages := .page #[0x117003d010d003900e0010b1bbb1e001cb31e000bad02000bc8001243,0x11b01200dc60bc8001244,0x37012000000bc8001245,0xe7005f1b371e0002c80002630052,0x5b00e51e001bb902460002478052,0xe7005b0103003200e500e41b371e00153b16801bb915f4082e00143b,0x5f01251e00082e00143c,0x11c012513db082e00143d,0x127005f011c012600e700321c091e0013db15d21b371680066600943b,0x1030128153b066600943d,0x1240123011f00fe00ea00e9024602c801c200d838c72c0c105601143b,0xb4012a3c00105601143c,0x106012a28f3105601143d,0x300f3001400ee000900ec000001640000014c0eff06a40bea000203,0xba012d128a0bea000204,0x5400fa0b4802000d48000242001a]
private def page29 : Pages := .page #[0x31e031f15ec0a16008e24,0x316031f0b7d0a16008e25,0x2f6003d2a811e000c810002a8804a,0x2fb02f610f32a811dbb0004d5804a,0x323003d031c02f3032202f01dbb1e0013d314180c8106fe065a001233,0x2f803240d00065a001234,0x3190324069b065a001235,0x32602f803190325032302f30cf50d00069b06a61dbb14180a26009233,0x3d03271e000a26009234,0x31c032713d30a26009235,0x321031e0329003d031d02f8159315ec1df91e0014f10d00088a000e4b,0x302032a157c088a000e4c,0x326032a0cf5088a000e4d,0x32c0302157f157c00003e]
private def page30 : Pages := .branch page28 page29
private def page31 : Pages := .branch page27 page30
private def page32 : Pages := .page #[0x32009f16800980008e24,0x8e009f0b750980008e25,0x9b009a0048008b0099008902e4018801db067628651f080e24010e23,0x9800a22cd20e24010e24,0x8a00a21a6d0e24010e25,0x37007b00290028003b003a00000576000007801c1314a4095c009033,0x9700a512e9095c009035,0xa10032003e003d009e007914f51680167f1e0013ad0ed207e2000e4b,0x7d00a7165207e2000e4c,0x3e003d00a600390042007b167f1e001c451e00095b0576095c001243,0xa800a90e70095c001244,0x80007e1ac51b49360f0002668052,0x80005f1ac51e00033a0002630052,0x5b007e1e001b4902b60002478052,0x80005b00a10032007e007d1ac51e0014f516801b49165207e200143b,0x5f00ae1e0007e200143c]
private def page33 : Pages := .page #[0x299029f2b1a1020011234,0x283029f1a2d1020011235,0x28b02880298003d02870254158516281d791e0014a70d1a087c000e4b,0x25f02a2158a087c000e4c,0x28e026102a10299025702562a852b2a2a4d2b1a012610d510f0018e4b,0x28902a4000a10f0018e4c,0x29a02a411e410f0018e4d,0x298003d02930039029702591d791e001cf91e000c1b012c0bf4001243,0x2a302a70d0e0bf4001244,0x262005b3b4b1e001d4b0002a88052,0x262005f3b4b1e001d4b0002a18052,0x2aa005f1d4b1e0000b40002630052,0x5b02a91e001d4b00b40002478052,0x2aa005b028b028802a9025f1d4b1e00158516281d4b158a087c00143b,0x5f02ad1e00087c00143c,0x2ac02ab02a602890262026100b400b400f4000a3b4b2b2a10e001143b]
private def page34 : Pages := .branch page32 page33
private def page35 : Pages := .page #[0x186019f0bdb0fe0018c44,0x110019f1e000fe0018c45,0x162015d103329431cbb0004d5804a,0x3d015f1e000d8a2b8a000242004a,0x3d01661e000bd71228000247804a,0x1a4016201a10186015d015c122810330e200bdb29431c100fbe011233,0x1a301a52b8a0fbe011234,0x18d01a519bf0fbe011235,0x197019101a2003d0190015f156316741cbb1e0014190d8a0858000e4b,0x16a01a815b80858000e4c,0x16601a80bd70858000e4d,0x19a016d01a701a30163016229e52b7a297d2b8a016e103310d8018e4b,0x19201ab006410d8018e4c,0x1a401ab122810d8018e4d,0x1a2003d019e0039016601651cbb1e001cb91e000bd701b20bee001243,0x1a901ae0d600bee001244]
private def page36 : Pages := .branch page34 page35
private def page37 : Pages := .branch page31 page36
private def page38 : Pages := .page #[0x5e005f0057002f005c00321a311e0012dd1680167f1680047400943b,0x5900601481047400943d,0x5004d0003004a00450044000003da000001fe1995136a0b5c00040b,0x700621e000b5c00040c,0x900620eff0b5c00040d,0x5400100b4800000b48000247801a,0x10000f000e000d001500470000078000000780095b03c8095c008603,0x5400660b48095c008604,0x18005600090063004b004a0eff12a20eff12a40b2501fe0b6e00880b,0x3300680d240b6e00880c,0x3006800000b6e00880d,0x6a0033001500540018000f0b6d0d24095b0b480eff07800b6200081b,0x56006b12a20b6200081c,0x51001e00640007004e004d1a5b1e001a5b1e000b2503da0b6e008a13,0x21006d0f000b6e008a14,0x5006d00000b6e008a15]
private def page39 : Pages := .page #[0x25d025c0257023f0226022500da00da012600163b252b3210d601143b,0xb402603c0010d601143c,0x24502602a7510d601143d,0x502310003022f017700ba00000378000000be1b73128a0b7c00040b,0x702631e000b7c00040c,0x17502630ffd0b7c00040d,0x238017c0b460a01014400028c001a,0x17c02660a01014408bd000263001a,0x23600100b2200000b22000247801a,0x14017b017c023601330266000001460a010b22040f0144047400001b,0x1002690000047400001d,0x100266026a0174017c017b000001440473069c0a0101460a02008603,0x236026b0b220a02008604,0x17001ba01bc0238022b0267040f07e20a010b4603e908bd0f5801801b,0x268026d0b220f5801801d,0x244008e1b320b750fbc00028c0022]
private def page40 : Pages := .branch page38 page39
private def page41 : Pages := .page #[0x122015e0bc70848000e4d,0x14e012b015d0159011f011e29a12baa29432bc601c20fb710ca018e4b,0x1460161009610ca018e4c,0x15a0161123810ca018e4d,0x158003d01540039012201521c131e001cb71e000bc701f80bd8001243,0x15f01640d8a0bd8001244,0x37016400000bd8001245,0x129005f1ba11e00025e0002630052,0x5b01271e001c0901f60002478052,0x129005b014b0032012701261ba11e00155316801c0915d2084800143b,0x5f01691e00084800143c,0x1600169140f084800143d,0x168016701630146012c012b01f6025e016e009639492baa108601143b,0xb4016c3c00108601143c,0x14e016c29a1108601143d,0x135012e014806a007e80002420002]
private def page42 : Pages := .branch page40 page41
private def page43 : Pages := .page #[0x3700df00000bae001245,0xb2005f1b111e0002ee0002630052,0x5b00b01e001b8f02700002478052,0xb2005b00d0003200b000af1b111e00151b16801b8f161e080c00143b,0x5f00e31e00080c00143c,0x9e00e313ad080c00143d,0xe5005f009e00e400b200321bb91e0013ad15f41b111680061c00943b,0xd000e6151b061c00943d,0xe200e100cb00ca00b600b5027002ee02d2012838612c300ff401143b,0xb400e83c000ff401143c,0xd300e828d30ff401143d,0x300c4001400bd000900b80000018a000001520eff06ae0be6000203,0xba00eb128a0be6000204,0x1000c6000e00ec00be00bd0000060a000006a409f5015209fc008603,0x5400ed0b4809fc008604,0x1400ed000009fc008605]
private def page44 : Pages := .page #[0x2dd02ae001802c5028b02c614c915840eff0fa215850c000a12008e23,0x2de02e0160a0a12008e24,0x2cb02e00b7b0a12008e25,0x2a602df02dc02c8028e028d00f400010323042a2a851b1a102a010e23,0x2b002e32b20102a010e24,0x2c702e31a77102a010e25,0x3902a81e00011a1f1a0002420042,0x29300371cf900001cf90002668042,0x2d902a002e702e6029602951a471afa1cf91f1a0dcc1cdb1042018c43,0x2db02e80cc51042018c44,0x11002e81e001042018c45,0x2a1003d2a4d1e000c4d0002a8804a,0x2a502a110e52a4d1d990004d5804a,0x3d02a31e000d0e2b0e000242004a,0x3d02eb1e000c4d11b2000247804a,0x2ec003d02d6029e02eb02cf1d991e0013a7143c0c4d07280610001233]
private def page45 : Pages := .branch page43 page44
private def page46 : Pages := .page #[0x1d101cd01da003d01cc01a9156f16541cf91e00144b0d600866000e4b,0x1b501e015a80866000e4c,0x1b001e00bed0866000e4d,0x1d401b801df01db01ad01ac2a252b5829ab2b600150107310e0018e4b,0x1ce01e3004410e0018e4c,0x1dc01e3121210e0018e4d,0x1da003d019e003901b001af1cf91e001cb91e000bed01720bee001243,0x1e101e60d420bee001244,0x1b9005b3a8d1e001c8d0002a88052,0x1b9005f3a8d1e001c8d0002a18052,0x1e9005f1c8d1e0001720002630052,0x5b01e81e001c8d01720002478052,0x1e9005b01d101cd01e801b51c8d1e00156f16541c8d15a8086600143b,0x5f01ec1e00086600143c,0x1e201ec1453086600143d,0x1eb01ea01e501ce01b901b801720172013200443a8d2b5810c001143b]
private def page47 : Pages := .branch page45 page46
private def page48 : Pages := .branch page42 page47
private def page49 : Pages := .branch page37 page48
private def page50 : Pages := .branch page24 page49
private def page51 : Pages := .page #[0x8018,0x10000f000e000d000c000b0000078000000780077f0780095c008603,0x10018,0x1200110f00095c008604,0x18000,0x1400110000095c008605,0x18020,0x20,0x8020,0x18001700090008001600020eff16800eff14a4077f0780095c00880b,0x10020,0x1a00190f00095c00880c,0x300190000095c00880d,0x18028,0x28,0x8028]
private def page52 : Pages := .page #[0x3d01e11e000d422b42000242004a,0x1b001e101f90028020f003a0bed0d4205f307801d2314a40982009233,0x3d02111e000982009234,0x1dc01e4020e01fe01df01de1212109b0de60c2329ab1b980fe2011233,0x21002132b420fe2011234,0x1fc02131a050fe2011235,0x2050201020f003d020001e1157916381d231e0014790d420870000e4b,0x1ed0216159a0870000e4c,0x20801f00215021001e501e42a572b4029e72b420132109b10e8018e4b,0x2020218002a10e8018e4c,0x1dc0218121210e8018e4d,0x20f003d019e003901b001e71d231e001cb91e000bed01540bee001243,0x217021b0d2a0bee001244,0x1f1005b3ae51e001ce50002a88052,0x1f1005f3ae51e001ce50002a18052,0x21e005f1ce51e00011a0002630052]
private def page53 : Pages := .branch page51 page52
private def page54 : Pages := .page #[0x38040,0x110010e1e000f50018c45,0x3d00de1e000e122c12000242004a,0xdc00e01b430bad26f1000266804a,0xdc00de1b430e120d31000263004a,0x3d00e01e000bad1252000247804a,0xe000de00fb002800dc003a0bad0e12057f07801b4314a40864009233,0xfd011613570864009235,0x1150114011100f70113005212520d310eb00bd126f11c240fa8011233,0xf6011818c50fa8011235,0x10300320117003d009e00de153b16801bbb1e0013ad0e12082e000e4b,0xe4011a15f4082e000e4c,0xe0011a0bad082e000e4d,0x10600e90119011200cb011428f32c0c286d2c1202d20d311090018e4b,0xfe011d00d81090018e4c,0x115011d12521090018e4d]
private def page55 : Pages := .page #[0x2d5030f0a9c0a16008604,0x14030f00000a16008605,0x2e402cb1af60b7b0f7a00028c0022,0x2dc02e403231af60be80004f10022,0x1803120308030a02cb02ca0eff0f7a1111126e0b7b00840b7e00880b,0x31303140be80b7e00880c,0x3031400000b7e00880d,0x2d602f3031102d502d3030c13a714180a150a9c064b00ac069c000c1b,0x2f0031706fe069c000c1c,0x1003170000069c000c1d,0x31902f00010031802d602d5069b06fe0000006213a70a9c09be008c1b,0x2f3031a141809be008c1c,0x311031a0a1509be008c1d,0x2fc02e500c02aa114f10004f4803a,0x2fc030400c02b1815ec0004f1003a,0x31d03020018031202e2031314f1157c0eff0f7a158d0be80a16008e23]
private def page56 : Pages := .branch page54 page55
private def page57 : Pages := .branch page53 page56
private def page58 : Pages := .page #[0x74008f11e40b7200081c,0x72001e00850007006f006e1a731e001a731e000b6d03920b76008a13,0x2100910f000b76008a14,0x5009100000b76008a15,0x930021008e0033007200740b750f000b750d241a7311e40b76000a23,0x1800940eff0b76000a25,0x29002800100090002d0054000007800000067212b70b48095c008c1b,0x880096098d095c008c1d,0x32007d168016522cd2000242003a,0x77007514c9139b2865000266803a,0x77007d14c916520188000263003a,0x3200751680139b02e4000247803a,0x770032008e00330075007414c916800b750d24139b11e404ae000e23,0x7d009c165204ae000e24,0x18009c0eff04ae000e25,0x9e007d0018009d0077003313ad16520eff11a414c90d240980008e23]
private def page59 : Pages := .page #[0x288028f16280784008e2c,0x3902591e00012c1f2c0002420042,0x370259027b027a019e024f0000012c062307581cb91456097c009033,0x2800292137d097c009035,0x283025101d60291024b024a1a2d1b2a1cb91f2c0dd61ca11034018c43,0x28502940ca71034018c44,0x11002941e001034018c45,0x252003d2a1b1e000c1b0002a8804a,0x256025210d52a1b1d790004d5804a,0x3d02541e000d1a2b1a000242004a,0x3d02971e000c1b11e4000247804a,0x298003d0280024f0297027a1d791e00137d14560c1b075805c6001233,0x254029b0d1a05c6001234,0x2970254027b029c0298024f0c1b0d1a062307541d79145609c4009233,0x3d029d1e0009c4009234,0x29a0256029602850252025111e410d50dcc0ca72a1b1b2a1020011233]
private def page60 : Pages := .branch page58 page59
private def page61 : Pages := .page #[0x163014e016e29a114190004f4803a,0x163016d016e2b7a16740004f1003a,0x14b016a155315b80064000263003a,0x14b0191008e014a01900180155316740b750ca21419110804ca000e23,0x16a019315b804ca000e24,0x190016a00180194014b014a141915b80eff10ee15530ca209ee008e23,0x1910195167409ee008e24,0x8e01950b7509ee008e25,0x1630192018f0181014e014d016e0064026b059229a11c7e0f70010e23,0x16d01982b7a0f70010e24,0xc001981a750f70010e25,0x3901651e0001b21fb20002420042,0x15400371cb700001cb70002668042,0x370165018500280154003a000001b2059f07801cb714a4095c009033,0x18a019d135d095c009035,0x18d015c019c019b0157015619bf1c101cb71fb20e501b870fe0018c43]
private def page62 : Pages := .branch page60 page61
private def page63 : Pages := .branch page57 page62
private def page64 : Pages := .page #[0x1e004f1e000b5c000a24,0x18004f0eff0b5c000a25,0x3a002814a407801c240002420032,0x2900280010000f002d002c000007800000078012b70d24095c008c1b,0x3a005314a4095c008c1c,0x340032004b00330030005012b716800b250d240eff12a403de000e23,0x2f0055168003de000e24,0x1800550eff03de000e25,0x57002f001800560034003312dd16800eff12a212b70d24095c008e23,0x4b00580b25095c008e25,0x8050,0x10050,0x18050,0x5c005b00590032005a002f167f1e0014811680167f1680075400143b,0x57005d12dd075400143d,0x50]
private def page65 : Pages := .page #[0x1dc0219024b023b02150214121210bd0dd60c7729e71b601000011233,0x24d02502b2a1000011234,0x23902501a1b1000011235,0x242023e024c003d023d0217157f162e1d531e0014970d2a0876000e4b,0x222025315900876000e4c,0x24502250252024d021a02192a752b322a1b2b2a012a10bd10ec018e4b,0x23f0255001610ec018e4c,0x1dc0255121210ec018e4d,0x24c003d019e003901b0021c1d531e001cb91e000bed013c0bee001243,0x25402580d1a0bee001244,0x226005b3b251e001d250002a88052,0x226005f3b251e001d250002a18052,0x25b005f1d251e0000da0002630052,0x5b025a1e001d2500da0002478052,0x25b005b0242023e025a02221d251e00157f162e1d251590087600143b,0x5f025e1e00087600143c]
private def page66 : Pages := .branch page64 page65
private def page67 : Pages := .page #[0x10d00371cb300001cb30002668042,0x141003a010d0039013f0121135b14a41cb31e00058701fe0588000c43,0x28015107800588000c44,0x370152013f0028010d003a000001f8058707801cb314a4095c009033,0x1410153135b095c009035,0x14400520150014f0111010f198d1c241cb31ffe0eb01b210fb0018c43,0x13c01550bd70fb0018c44,0x11001551e000fb0018c45,0x11e01190fb7286d1c130004d5804a,0x3d011b1e000dc62bc6000242004a,0x3d01221e000bc71238000247804a,0x15a011e0157013c0119005212380fb70e500bd7286d1c240fb6011233,0x159015b2bc60fb6011234,0x144015b198d0fb6011235,0x14b00320158003d011c011b155316801c131e0013db0dc60848000e4b,0x126015e15d20848000e4c]
private def page68 : Pages := .branch page66 page67
private def page69 : Pages := .page #[0x8e00ce0b7509a6008e25,0xcb00ca00c200c100c900bf02d2012801ff062e28a31ea40e5e010e23,0xb500d12c300e5e010e24,0xc000d11a750e5e010e25,0xc8003a00a60039002900aa135114a41c451e00000005140574000c43,0x2800d407800574000c44,0x3700d400000574000c45,0x3700d500d6002800a6003a0000020c057307801c4514a4095c009033,0xc800d71351095c009035,0x3e003d00c8003a00420028167f1e00135114a4095b07800574001233,0xd600d905730574001235,0xda00a800d60028003e003a0ae70e7005730780167f14a407f2009233,0xc800db135107f2009235,0xd0003200dc003d009e00a8151b16801b431e0013ad0e70080c000e4b,0xaf00dd161e080c000e4c,0xdc003d00d8003900da00d51b431e001cad1e000ae7020c0bae001243]
private def page70 : Pages := .page #[0x29602830dcc1a2d06310004f48032,0x280029e02c1027f02d002ba137d143c0a070ada063100fc064c000c1b,0x2cf02d10728064c000c1c,0x1002d10000064c000c1d,0x2d302cf001002d20280027f064b0728000000dc137d0ada09a0008c1b,0x29e02d4143c09a0008c1c,0x2c102d40a0709a0008c1d,0x296028502bc02c3028302820dcc0ca70ada09071a2d0afe1046010c1b,0x2a002d71afa1046010c1c,0x1bc02d70a011046010c1d,0x2c7028d02d902a0028602851a771b1a1a471afa03170ca710f0018833,0x2c802da042a10f0018834,0x29602da0dcc10f0018835,0x2a6028e00f42a8514c90004f4803a,0x2a602b000f42b20160a0004f1003a,0x28b02ae158515840001000263003a]
private def page71 : Pages := .branch page69 page70
private def page72 : Pages := .page #[0x1cd01cf165409fa008e24,0x8e01cf0b7509fa008e25,0x1ad01ce01cb01c2019a01990150004402b1051e29e51c0a0fb0010e23,0x1b801d22b580fb0010e24,0xc001d21a750fb0010e25,0x3901af1e0001721f720002420042,0x19e00371cb900001cb90002668042,0x1c901a601d601d501a101a019e31bcc1cb91f720e201bbb1004018c43,0x1c601d70bdd1004018c44,0x11001d71e001004018c45,0x1ac01a71073297d1cf90004d5804a,0x3d01a91e000d602b60000242004a,0x3d01b01e000bed1212000247804a,0x1dc01ac01d901c601a701a6121210730dfc0bdd297d1bcc0fc8011233,0x1db01dd2b600fc8011234,0x1c901dd19e30fc8011235]
private def page73 : Pages := .branch page71 page72
private def page74 : Pages := .branch page68 page73
private def page75 : Pages := .branch page63 page74
private def page76 : Pages := .page #[0x8038,0x30002f00180025002e001a0eff16800eff136a0eff0f00095c008e23,0x10038,0x3200311680095c008e24,0x1c0031095b095c008e25,0x18040,0x40,0x8040,0x370036002900280035002b0000078000000780167f1680095c009033,0x10040,0x3900381e00095c009034,0x2d003812b7095c009035,0x8048,0x10048,0x18048,0x3e003d003b0039003c0036167f1e001c131e00077f0780095c001243]
private def page77 : Pages := .page #[0x95001e01770007009300921a751e001b731e000b75038a0b76008a13,0x20a02300eee0b76008a14,0x93020a008e02040095022c0b750eee0b750c341a750fe80b7c000a23,0x1802320eff0b7c000a25,0x20e01fc0de61a05060f0004f48032,0x234002800100227018a0054060f078000000192135d0b48095c008c1b,0x2120235147e095c008c1c,0x20e01fe0065022a01fc01fb0de60c230b4808951a050b94101a010c1b,0x21402371b60101a010c1c,0x1bc02370a01101a010c1d,0xc002070239021401ff01fe1a751b5e1a1b1b6002e30c2310ea018833,0x22d023a047210ea018834,0x20e023a0de610ea018835,0x21a0208012a2a5714970004f4803a,0x21a0225012a2b32162e0004f1003a,0x2050222157915900016000263003a]
private def page78 : Pages := .branch page76 page77
private def page79 : Pages := .page #[0xef001009fb000009fb000266801a,0xef00fa09fb020007fb000263001a,0x1400ee00ef0054000e00fa0000014c09fb0b4800000200041000001b,0x1001320000041000001d,0x1000fa0133012e00ef00ee00000200040f06a009fb014c0a00008603,0x5401340b480a00008604,0x14013400000a00008605,0x8e01000b75114605d00002630022,0x10200180cba0eff02450002478022,0x180100000900ba008e00f30eff11460eff128a0b7501640b7600880b,0x10201390cba0b7600880c,0xfd00fb1357057f18d70002668032,0xfd0028135707800bd70002630032,0xfd003a0136005400fb00fa135714a409ff0b48057f02000588000c1b,0x28013d07800588000c1c,0x10013d00000588000c1d]
private def page80 : Pages := .branch page78 page79
private def page81 : Pages := .page #[0x9e00ae13ad07e200143d,0xb0005f009e00af008000321b8f1e0013ad161e1ac51680061c00943b,0xa100b114f5061c00943d,0xad00ac009b009a00ab009802b6033a02e40188360f2cd20fd001143b,0x20050,0xb400b33c000fd001143c,0xa400b328910fd001143d,0x3008d0014008700090082000001ae000001ba0eff06cc0bde000203,0x8400b7128c0bde000204,0x500920003008d008500840000038a000001ae1a73128c0b7600040b,0x700b91e000b7600040c,0x900b90eff0b7600040d,0x100090000e00b80088008700000672000006ae098d01ba09f6008603,0x5400bc0b4809f6008604,0x1400bc000009f6008605,0xa0009d0d0011a41ea40002420022]
private def page82 : Pages := .page #[0xb402af3c0010e001143c,0x28e02af2a8510e001143d,0x26c01740120069c07bc0002420002,0x14026a0000047304730002668002,0x302730014026c017501740000009e000001200ffd069c0bf2000203,0x26402b412840bf2000204,0x26a02b404730bf2000205,0x502760003027302650264000003460000009e1b7912840b8a00040b,0x702b71e000b8a00040c,0x2b602b710650b8a00040d,0x282017c0afe0a0100fc00028c001a,0x17c02ba0a0100fc0905000263001a,0x27f00100ada00000ada000247801a,0x14026c017c027f026a02ba000001200a010ada047300fc051a00001b,0x1002bd0000051a00001d,0x1002ba02be02b5017c026c000000fc051906920a0101200a08008603]
private def page83 : Pages := .branch page81 page82
private def page84 : Pages := .page #[0x3701ae00000bee001245,0x16e005f3a271e001c270002a18052,0x1b1005f1c271e0001d80002630052,0x5b016b1e001c5701a80002478052,0x1b1005b01970191016b016a1c271e00156316741c5715b8085800143b,0x5f01b41e00085800143c,0x1aa01b4142f085800143d,0x1b301b201ad0192016e016d01a801d8015000643a272b7a10a801143b,0xb401b73c0010a801143c,0x19a01b729e510a801143d,0x17b01740146069c07e20002420002,0x1401740000069c069c0002630002,0x17c00100a0100000a01000266801a,0x17c01880a0101f4080d000263001a,0x17001ba01bc018c017f01bd040f07e20a010c500361080d0ed001801b,0x1bb01be069c0ed001801c]
private def page85 : Pages := .branch page83 page84
private def page86 : Pages := .branch page80 page85
private def page87 : Pages := .page #[0x6f0021006a0033005100560b6d0f000b6d0d241a5b12a20b74000a23,0x1e00701e000b74000a24,0x1800700eff0b74000a25,0x590032006a003300570071148116800b6d0d2412dd128c049c000e23,0x2f00731680049c000e24,0x1800730eff049c000e25,0x75002f0018007400590033139b16800eff11e414810d24095c008e23,0x6a00760b6d095c008e25,0x770032003e003d0075004014c91680167f1e00139b0f0007ae000e4b,0x2f0078168007ae000e4c,0x3e003d003b003900420041167f1e001c131e00095b05a4095c001243,0x79007a0ed2095c001244,0x61005b00770032005e002f18f51e0014c916801a31168007ae00143b,0x5f007c1e0007ae00143c,0x75007c139b07ae00143d,0x7e005f0075007d006100321b491e00139b165218f5168005fc00943b]
private def page88 : Pages := .page #[0x23c024403031b320c160004f10022,0x8e026f0b750fbc04460002630022,0x18026f01750264008e022f0eff0fbc0ffd12840b7500be0b7800880b,0x27002720c160b7800880c,0x3027200000b7800880d,0x233001e02650007009302311a7b1e001b791e000b7503780b78008a13,0x24702750ebe0b78008a14,0x5027500000b78008a15,0x2770247027402700233026f0b770ebe0b770c161a7b0fbc0b8a000a23,0x1802780eff0b8a000a25,0x23b02510c771b2a07580004d00032,0x24b02390dd61a1b06230004f48032,0x18a024f017c0236027b0266135d14560a010b22062301440618000c1b,0x27a027c07580618000c1c,0x27b027a0010027d018a02360623075800000140135d0b22097c008c1b,0x24f027e1456097c008c1c]
private def page89 : Pages := .branch page87 page88
private def page90 : Pages := .page #[0x1401330000040f040f0002668002,0x14012e000006a006a00002630002,0x13501330148040f02c70002478002,0x3013a001401350009012e00000144000001480eff06a00bee000203,0xba0173128a0bee000204,0x1330173040f0bee000205,0x500920003013a00bb00ba0000038a000001441a75128a0b7600040b,0x17501760ffd0b7600040d,0x136001009ff000009ff000266801a,0x136013e09ff01f80807000263001a,0x10013e0133017401360135000001f8040f069c09ff01480a02008603,0x54017a0b480a02008604,0x14017a00000a02008605,0x170016f0178014301720179040f07e809ff0c9202c708070eaa01801b,0x171017d06a00eaa01801c,0x65017d0b480eaa01801d]
private def page91 : Pages := .branch page89 page90
private def page92 : Pages := .page #[0x8e00cd0b75117005fa0002630022,0xcf00180cda0eff02250002478022,0x1800cd000900ba008e00c40eff11700eff128a0b75018a0b7600880b,0xcf00f20cda0b7600880c,0x8e00cf00ef0054001800c60b750cda09fb0b480eff060a0ba600081b,0xcd00f411700ba600081c,0xc800d61351057318c50002668032,0xc80028135107800bd10002630032,0x3a00d614a405730f300002478032,0xc8003a00ef005400d600f5135114a409fb0b48057305ca0580000c1b,0x2800f907800580000c1c,0x1000f900000580000c1d,0xfb0028001000fa00c80054057f07800000020013510b48095c008c1b,0xef00fc09fb095c008c1d,0xd000e4151b15f400d8000263003a,0xd00032008e00cf009e00cd151b16800b750cda13ad117004ae000e23]
private def page93 : Pages := .page #[0x2a302ef0d0e0610001234,0x2d302ef064b0610001235,0x2f102a302d302f002ec029e0c5b0d0e064b06fe1d99143c09e8009233,0x3d02f21e0009e8009234,0x2ee02a502ea02db02a102a011b210e50dbe0cc52a4d1afa103a011233,0x2ed02f42b0e103a011234,0x2d902f41a47103a011235,0x2e202de02ec003d02dd02a3158d160a1d991e0014c90d0e0884000e4b,0x2ae02f715840884000e4c,0x2f102f70c5b0884000e4d,0x2e502b002f602ed02a602a52aa12b202a812b0e00f410e510f2018e4b,0x2df02fa000110f2018e4c,0x2ee02fa11b210f2018e4d,0x2b1005b3b651e001d650002a88052,0x2b1005f3b651e001d650002a18052,0x2fe005f1d651e00009a0002630052]
private def page94 : Pages := .branch page92 page93
private def page95 : Pages := .page #[0xb401ef3c0010c001143c,0x1d401ef2a2510c001143d,0x17001ba01bc01c801c001bf040f07e20a010bea038708330f0601801b,0x1bb01f2069c0f0601801c,0x6501f20b480f0601801d,0x1d3008e1ba80b75103200028c0022,0x8e01f50b75103204bc0002630022,0x1801f5017500ba008e01c50eff10320ffd128a0b7501100b7600880b,0x1d001f70c5a0b7600880c,0x1d901c90dfc19e305f30004f48032,0x1d901c6006501f301c901c80dfc0bdd0b48086919e30bea1004010c1b,0x1de01fa1b981004010c1c,0x1bc01fa0a011004010c1d,0xc001d301fc01de01cb01c61a751ba81a051b9802b10bdd10e0018833,0x1f601fd04bc10e0018834,0x1d901fd0dfc10e0018835]
private def page96 : Pages := .branch page94 page95
private def page97 : Pages := .branch page91 page96
private def page98 : Pages := .branch page86 page97
private def page99 : Pages := .branch page75 page98
private def page100 : Pages := .branch page50 page99
private def data1 : Reader 11 := page100.read (by decide)
private def assumptions1 : List (Fact 11) := []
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
private theorem part1_528 : Segment initial assumptions1 data1 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part1_576 : Segment initial assumptions1 data1 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part1_624 : Segment initial assumptions1 data1 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part1_672 : Segment initial assumptions1 data1 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part1_720 : Segment initial assumptions1 data1 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part1_768 : Segment initial assumptions1 data1 768 814 := segment_of_test 768 46 (by decide +kernel)
private theorem leaf1 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p)  : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=813) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 part1_144)) (append_segment (append_segment part1_192 part1_240) (append_segment part1_288 part1_336))) (append_segment (append_segment (append_segment part1_384 part1_432) (append_segment part1_480 part1_528)) (append_segment (append_segment part1_576 part1_624) (append_segment part1_672 (append_segment part1_720 part1_768))))) (by decide +kernel)
  unfold assumptions1
  simp
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  exact leaf1 p hs hd
end CirclePackingQuarter.C000000000B050D0D

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000B090B0D
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v5 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v6 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v7 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v9 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v10 : Box := ⟨⟨2880,3840⟩,⟨2880,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
private def v11 : Box := ⟨⟨0,960⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v12 : Box := ⟨⟨1920,2642⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v13 : Box := ⟨⟨3118,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v14 : Box := ⟨⟨0,722⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v15 : Box := ⟨⟨1198,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v16 : Box := ⟨⟨2880,3840⟩,⟨1198,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v17 : Box := ⟨⟨0,960⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v18 : Box := ⟨⟨2880,3840⟩,⟨2396,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v19 : Box := ⟨⟨0,722⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v20 : Box := ⟨⟨1198,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v21 : Box := ⟨⟨0,960⟩,⟨0,246⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v22 : Box := ⟨⟨3118,3840⟩,⟨0,246⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v23 : Box := ⟨⟨0,565⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v24 : Box := ⟨⟨1355,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v25 : Box := ⟨⟨2880,3840⟩,⟨1198,1444⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v26 : Box := ⟨⟨2880,3840⟩,⟨2396,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v27 : Box := ⟨⟨2880,3840⟩,⟨3594,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
private def v28 : Box := ⟨⟨0,960⟩,⟨2396,2519⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v29 : Box := ⟨⟨782,960⟩,⟨0,123⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v30 : Box := ⟨⟨1920,2642⟩,⟨0,653⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v31 : Box := ⟨⟨0,178⟩,⟨1198,1321⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v32 : Box := ⟨⟨1507,1920⟩,⟨1030,1489⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v33 : Box := ⟨⟨782,960⟩,⟨2396,2519⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v34 : Box := ⟨⟨2171,2451⟩,⟨0,279⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v35 : Box := ⟨⟨3560,3840⟩,⟨0,169⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v36 : Box := ⟨⟨1583,1803⟩,⟨1210,1489⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v37 : Box := ⟨⟨3024,3320⟩,⟨1275,1444⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v38 : Box := ⟨⟨782,941⟩,⟨0,123⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v39 : Box := ⟨⟨2292,2330⟩,⟨0,32⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v40 : Box := ⟨⟨3802,3840⟩,⟨0,169⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v41 : Box := ⟨⟨1583,1644⟩,⟨1341,1373⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v42 : Box := ⟨⟨3037,3142⟩,⟨1275,1342⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v43 : Box := ⟨⟨3722,3840⟩,⟨2575,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v44 : Box := ⟨⟨3802,3840⟩,⟨0,34⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v45 : Box := ⟨⟨4571,1644⟩,⟨1341,1373⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v46 : Box := ⟨⟨3037,110⟩,⟨1308,1342⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v47 : Box := ⟨⟨0,960⟩,⟨2520,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v48 : Box := ⟨⟨520,960⟩,⟨0,246⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v49 : Box := ⟨⟨1920,2642⟩,⟨0,775⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v50 : Box := ⟨⟨0,440⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v51 : Box := ⟨⟨1355,1920⟩,⟨960,1611⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v52 : Box := ⟨⟨783,960⟩,⟨2520,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v53 : Box := ⟨⟨0,177⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v54 : Box := ⟨⟨1566,1920⟩,⟨3551,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v55 : Box := ⟨⟨3074,3840⟩,⟨3594,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
private def v56 : Box := ⟨⟨1920,2515⟩,⟨0,499⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v57 : Box := ⟨⟨3245,3840⟩,⟨0,220⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v58 : Box := ⟨⟨1479,1920⟩,⟨1112,1611⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v59 : Box := ⟨⟨2965,3840⟩,⟨1224,1444⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v60 : Box := ⟨⟨2880,3840⟩,⟨2422,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v61 : Box := ⟨⟨1972,2388⟩,⟨0,374⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v62 : Box := ⟨⟨3485,3840⟩,⟨0,183⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v63 : Box := ⟨⟨1479,1825⟩,⟨1237,1611⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v64 : Box := ⟨⟨2974,3170⟩,⟨1261,1444⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v65 : Box := ⟨⟨3644,3840⟩,⟨2422,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v66 : Box := ⟨⟨3074,3840⟩,⟨3620,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
private def v67 : Box := ⟨⟨2974,3170⟩,⟨1261,1375⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v68 : Box := ⟨⟨3871,3840⟩,⟨2528,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v69 : Box := ⟨⟨3074,3043⟩,⟨3620,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
def initial : Vector Box 11 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10],rfl⟩
private def e1 : List (Edit 11) := [.pair 1 2 .x 1198,.pair 0 3 .y 1198,.pair 3 4 .x 1198,.pair 2 5 .y 1198,.pair 3 6 .y 1198,.pair 5 7 .y 1198,.pair 6 8 .y 1198,.pair 8 9 .x 1198]
private def s1 : Vector Box 11 := ⟨#[v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v10],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 11) := [.pair 7 10 .y 1198,.pair 0 3 .y 1198,.pair 3 4 .x 1355,.pair 2 5 .y 1198,.pair 3 6 .y 1198,.pair 5 7 .y 1198,.pair 0 3 .y 1198,.pair 2 5 .y 1198]
private def s2 : Vector Box 11 := ⟨#[v21,v12,v22,v23,v24,v25,v17,v26,v19,v20,v27],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def b3 : Vector Box 11 := ⟨#[v21,v12,v22,v23,v24,v25,v28,v26,v19,v20,v27],rfl⟩
private theorem bc3 : lowerBranch s2 6 .y 2519 = b3 := by decide +kernel
private def e4 : List (Edit 11) := [.pair 3 6 .x 782,.pair 3 6 .y 1198,.pair 4 6 .y 1030,.pair 3 0 .x 782,.pair 0 3 .y 1198,.pair 0 4 .y 1030,.pair 1 4 .y 836,.pair 3 4 .x 1507]
private def s4 : Vector Box 11 := ⟨#[v29,v30,v22,v31,v32,v25,v33,v26,v19,v20,v27],rfl⟩
private theorem c4 : e4.foldl (perform 1536) b3 = s4 := by decide +kernel
private def e5 : List (Edit 11) := [.pair 4 5 .x 1478,.pair 0 1 .x 1389,.pair 1 2 .x 1389,.pair 1 4 .y 1210,.pair 5 2 .x 520,.pair 2 5 .y 1275,.pair 4 5 .x 1517,.pair 6 4 .x 801]
private def s5 : Vector Box 11 := ⟨#[v29,v34,v35,v31,v36,v37,v33,v26,v19,v20,v27],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private def e6 : List (Edit 11) := [.pair 4 6 .y 1146,.pair 5 7 .x 698,.pair 5 7 .y 1300,.pair 0 1 .x 1510,.pair 1 2 .x 1510,.pair 4 1 .x 686,.pair 1 4 .y 1341,.pair 1 5 .x 745]
private def s6 : Vector Box 11 := ⟨#[v38,v39,v40,v31,v41,v42,v33,v43,v19,v20,v27],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def e7 : List (Edit 11) := [.pair 1 5 .y 1278,.pair 5 2 .x 745,.pair 2 5 .y 1308,.pair 5 4 .x 1534]
private def s7 : Vector Box 11 := ⟨#[v38,v39,v44,v31,v45,v46,v33,v43,v19,v20,v27],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
private theorem n3 : ¬ ∃ p : Fin 11 → Point, fits b3 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h4 := edits_sound h0 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have inv : ((s7[4]).span .x).hi < ((s7[4]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h7 4) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b8 : Vector Box 11 := ⟨#[v21,v12,v22,v23,v24,v25,v47,v26,v19,v20,v27],rfl⟩
private theorem bc8 : upperBranch s2 6 .y 2519 = b8 := by decide +kernel
private def e9 : List (Edit 11) := [.pair 8 6 .x 783,.pair 6 9 .x 783,.pair 6 9 .y 1031,.pair 9 10 .x 1508,.pair 3 6 .x 520,.pair 4 6 .y 1031,.pair 3 0 .x 520,.pair 1 4 .y 836]
private def s9 : Vector Box 11 := ⟨#[v48,v49,v22,v50,v51,v25,v52,v26,v53,v54,v55],rfl⟩
private theorem c9 : e9.foldl (perform 1536) b8 = s9 := by decide +kernel
private def e10 : List (Edit 11) := [.pair 3 4 .x 1457,.pair 4 5 .x 1457,.pair 1 2 .x 1325,.pair 1 4 .y 1112,.pair 3 4 .x 1479,.pair 2 5 .y 1224,.pair 4 5 .x 1486,.pair 5 7 .y 1198]
private def s10 : Vector Box 11 := ⟨#[v48,v56,v57,v50,v58,v59,v52,v60,v53,v54,v55],rfl⟩
private theorem c10 : e10.foldl (perform 1536) s9 = s10 := by decide +kernel
private def e11 : List (Edit 11) := [.pair 7 10 .y 1198,.pair 0 1 .x 1452,.pair 1 2 .x 1452,.pair 1 4 .y 1237,.pair 5 2 .x 520,.pair 2 5 .y 1261,.pair 4 5 .x 1495,.pair 5 7 .x 670]
private def s11 : Vector Box 11 := ⟨#[v48,v61,v62,v50,v63,v64,v52,v65,v53,v54,v66],rfl⟩
private theorem c11 : e11.foldl (perform 1536) s10 = s11 := by decide +kernel
private def e12 : List (Edit 11) := [.pair 5 7 .y 1267,.pair 10 7 .x 797]
private def s12 : Vector Box 11 := ⟨#[v48,v61,v62,v50,v63,v67,v52,v68,v53,v54,v69],rfl⟩
private theorem c12 : e12.foldl (perform 1536) s11 = s12 := by decide +kernel
private theorem n8 : ¬ ∃ p : Fin 11 → Point, fits b8 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h9 := edits_sound h0 hd e9
  rw [c9] at h9
  have h10 := edits_sound h9 hd e10
  rw [c10] at h10
  have h11 := edits_sound h10 hd e11
  rw [c11] at h11
  have h12 := edits_sound h11 hd e12
  rw [c12] at h12
  have inv : ((s12[7]).span .x).hi < ((s12[7]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h12 7) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  rcases branch_choice h2 6 .y 2519 with hb | hb
  · rw [bc3] at hb
    exact n3 ⟨p,hb,hd⟩
  · rw [bc8] at hb
    exact n8 ⟨p,hb,hd⟩
end CirclePackingQuarter.C000000000B090B0D

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C000000000B0A050F
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 11 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩,⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩,⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩,⟨⟨2880,3840⟩,⟨2880,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x0,0x8008,0x10000,0x18000,0x10008,0x18008,0x5000400030002000100000000078000000780077f0780095c000203,0x8,0x700060f00095c000204,0x8000,0x900060000095c000205,0x8010,0x10010,0x18010,0xd000c00050004000b000700000780000007800eff0f00095c00040b,0x10]
private def page1 : Pages := .page #[0x1603ff1e00096200062c,0x3c603ff13e1096200062d,0x3c604000401001603fb001313e1149e1d431e000c4107800670008a1b,0x3d204020da40670008a1c,0x3f00402062b0670008a1d,0x3f301e303fe03d503b803b724212580208f21fe166707bc103801862b,0x3a1040517da103801862c,0x3c8040506b5103801862d,0x40403d203c102d203c601ab0c9b0da4123712ca13e10a3a0a48000a33,0x3bf040809db0a48000a35,0x3bf01ab0409040003c103d209db0a3a1423149e12370da4054c008c2b,0x2d2040a12ca054c008c2c,0x3d303da0404040b03d0040012a313b60c9b0d7e1ced149e09aa000e2b,0x3b040c1e0009aa000e2c,0x409040c142309aa000e2d,0x40e003b0409040d03d3040b1dcd1e001423145612a30d7e06d4008e2b]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x1ea01ff1d8d0d06010e2d,0x1d9002e01c901d801d601ab1c9b1e001219137e0ab70a3a017e001233,0x1f00201093b017e001235,0x202002b01f001ab01d901d80ab90f00093b0a3a1c9b137e0a84009233,0x2e02031e000a84009234,0x1c9020312190a84009235,0x3e003d01fe003b01a30041167f1e0019d11e0018a514a4095c00943b,0x1fc02060f4b095c00943d,0x1e901e001db005101de01da02390696016601ec0e9903520ef4010203,0x1dd020800000ef4010205,0x4701e40209004e01e101e012b717920ef312c8104506960e9a01840b,0x48020a14a40e9a01840c,0x1e9020a02390e9a01840d,0x4c0081020c004801e501e4149319f010d314a420a517920e4c010613,0x1e3020d25800e4c010614,0x47020d12b70e4c010615]
private def page4 : Pages := .branch page2 page3
private def page5 : Pages := .page #[0xfa002400ff00f000eb00520b6d0f000fed139e11a90b4008c4000a33,0xfd0100091308c4000a35,0x4200ee0eff19512851000266803a,0x4100ee14a4195104ad000247803a,0xee003b001800160042001319511e001c131e000eff07800b0a008e1b,0x730104040f0b0a008e1d,0x105004100fa002400ee00ed0f1914a40b6d0f001951165807ae000e2b,0x3b01061e0007ae000e2c,0x101010611d707ae000e2d,0x30038,0x103010900f800f7010200f504ad0f0002a90aee285125580ba0010e2b,0xf6010a1d130ba0010e2d,0x38002b00fd005200f100f0095b0f0009130b401a49139e0a6e009233,0x2e010c1e000a6e009234,0xff010c0fed0a6e009235,0x3e003d0108003b00430041167f1e0019851e00185b14a4095c00943b]
private def page6 : Pages := .page #[0x1302ff078005d2008614,0xd02ff000005d2008615,0x4c008102fc004802b602b5149319f011c714a4217f16b80edc010613,0x1e3030225800edc010614,0x47030212b70edc010615,0x1c002d80bd700740b630002630022,0x2db001b0c8800000c880002478022,0x1b02d8000902f401c0026e00000074000001860bd701600be6008803,0x2db03070c880be6008804,0x3030700000be6008805,0x2cd02f101e602dd02f203050f9b12400bd70cec02630b630fb2018223,0x306030a0c880fb2018225,0x13702df0b7113411eb3000266802a,0x2e102c7030b02c2030c02f104970a8c032905401eb312400f42010a0b,0x2cd030d0f9b0f42010a0d,0x2df014402f80017013703001341164e138314a40b7101ae0baa008a13]
private def page7 : Pages := .branch page5 page6
private def page8 : Pages := .branch page4 page7
private def page9 : Pages := .page #[0x730018040f1c132023000266801a,0x730016040f1e0019f0000263001a,0x1b0079000900500075006e000003c4000001ec0b4503700b64008803,0x3008200000b64008805,0x77002f0083001d002a00790f7114a40b630f00077f03c407a2000c23,0x5200840b4007a2000c24,0x1b0084000007a2000c25,0x860052001b00850077001d07a10b400000039e0f710f000426008c23,0x8300870b630426008c25,0x38002b00860052007b002f095b0f0007a10b4018cd14a40976009233,0x2e00891e000976009234,0x8800890f890976009235,0x1b0085000900500083006e0000039e000001ec0b6303700b70008803,0x3008c00000b70008805,0x88008a008d001d008600850f89148a0b6f0f0007a1039e07ce000c23,0x52008e0b4007ce000c24]
private def page10 : Pages := .page #[0x26e00090160000001600002478002,0x2700266028000510264027f023f0576016001ec0f69034c0f84010203,0x4e028112c80f84010204,0x1dd028100000f84010205,0x4702690283004e0267026612b716d80f8312c8116b05760f4a01840b,0x48028414a40f4a01840c,0x2700284023f0f4a01840d,0x4c008102860048026a0269149319f0118914a4215f16d80eba010613,0x1e3028725800eba010614,0x47028712b70eba010615,0x27a0274027002850272004e03e70ab6023f055a1e0b12c80eb0010a0b,0x283028a0f830eb0010a0d,0x28901e3028b0150004c0274217125801e33254e14930ab60f4e01862b,0x81028c19f00f4e01862c,0x27c027b027a028d027e015005350eb003e70aa22b1f254e0d14010e2b,0x28b028e1e330d14010e2d]
private def page11 : Pages := .branch page9 page10
private def page12 : Pages := .page #[0x1b017e00000934000c25,0x1800052001b017f0158001d09330b400000020c0ff50f000426008c23,0x17b01810bd10426008c25,0x137002401820164016e00520b710f000ff7138212110b4008e0000a33,0x1800183093308e0000a35,0x172003b0f451e000eba000263003a,0x41017414a419c3051f000247803a,0x174003b001800160172001319c31e001c131e000f4507800b38008e1b,0x730187040f0b38008e1d,0x188004101370024017401440f4714a40b710f0019c3164e07b2000e2b,0x1840189121307b2000e2d,0x1860185017d015201760150051f0eba03110adc29c5254e0c4e010e2b,0x17c018b1d830c4e010e2d,0x38002b0180005201650164095b0f0009330b401a7313820a80009233,0x2e018d1e000a80009234,0x182018d0ff70a80009235]
private def page13 : Pages := .page #[0x356037f06250bb6008e1d,0x38003350369032c032a036711db148c0bdd0eec1b6915d40846000e2b,0x3b03811e000846000e2c,0x379038113a50846000e2d,0x383003b037903820380032c1beb1e0013a515ba11db0eec060e008e2b,0x3350384148c060e008e2c,0x36903840bdd060e008e2d,0x37e037d037b036b032f032e06dd0c94064908602deb23960fbe010e2b,0x37c0387328c0fbe010e2c,0x36303871f5d0fbe010e2d,0x333002e037402d2033101ab1cf71e00123512ca0baf0a3a0232001233,0x372038a09d90232001235,0x38b002b037201ab033302d20c0b0f0009d90a3a1cf712ca0ad4009233,0x374038c12350ad4009235,0x338003d0383003b0336033517431e001beb1e001adf148c09ec00943b,0x40038e1e0009ec00943c]
private def page14 : Pages := .branch page12 page13
private def page15 : Pages := .branch page11 page14
private def page16 : Pages := .branch page8 page15
private def page17 : Pages := .page #[0x10050,0x40003f1e00095c00943c,0x18038,0x42003f0eff095c00943d,0x4000a0780095b01db000247800a,0x500040003001e000a000800000780000005a4095b05a4095c000203,0x1000450d24095c000204,0xd0011000012b712b70002668012,0xd0017000014a414a40002630012,0xd002500050004001100100000046a0000078012b70d24095c00040b,0x17004914a4095c00040c,0x14001800001c131c13000266801a,0x13001807801c131493000247801a,0x41003b14a41e0032a4000242003a,0x4004a07800b4812c8000242000a,0x500040003001e000a004600000780000005a4095b03c8095c000203]
private def page18 : Pages := .page #[0x21d023f0d3a0bd8008804,0x236004e01e6021f0215023d0f3d12c80bd70da0023b0adb0f78018223,0x23e02410d3a0f78018225,0x13702210b7112231d95000266802a,0x2230152024202380243004e03df0adc023d05ac1d9512c80e9a010a0b,0x23602440f3d0e9a010a0d,0x23c01e302450150004c0152213f25801dd7254e14930adc0f2001862b,0x81024619f00f2001862c,0x22f01ab137a0a3a1db40002420032,0x22f021b137a093d0a3c0002478032,0x1c9022f01c0021d021b021a1219137a0bd70d3a093d00fc0940000c23,0x1ab024a0a3a0940000c24,0x1b024a00000940000c25,0x24c01ab001b024b01c9021d093f0a3a000000fa12190d3a0642008c23,0x22f024d137a0642008c24,0x24901ec023e023d01f5021f0a3c07df0d3a0adb1bed0da01016010c23]
private def page19 : Pages := .branch page17 page18
private def page20 : Pages := .page #[0x41012714a419a104fd000247803a,0x127003b001800160124001319a11e001c131e000f2f07800b2c008e1b,0x730141040f0b2c008e1d,0x142004101370024012701260f3b14a40b710f0019a1165007b2000e2b,0x3b01431e0007b2000e2c,0x13e0143120307b2000e2d,0x140013f013501340129013204fd0ed002f10ae0292f25500c1a010e2b,0x13301461d610c1a010e2d,0x38002b013a0052012c012b095b0f0009290b401a67138a0a7a009233,0x2e01481e000a7a009234,0x13c01480ff30a7a009235,0x3e003d0145003b012e0041167f1e0019b51e00188b14a4095c00943b,0x142014b0f3b095c00943d,0x1b0139000900500131013000000216000001ec0bcd03320bd0008803,0x1d014d0f000bd0008804,0x3014d00000bd0008805]
private def page21 : Pages := .page #[0x30b02c2033b033a02cd03390329054000a201860f9b02280fe6010203,0x33c034011ba0fe6010204,0x1dd034000000fe6010205,0x300001701ae14a416520002420012,0xd02f80000138313830002668012,0x30002f801ae138311d50002478012,0xd030002ca031702f802f7000001ae052d06d813830ae209da00040b,0x17034614a409da00040c,0x33f034609d909da00040d,0x33f03470348001702ca030009d90aca13b314a4052d01ae053c008213,0x317034906d8053c008214,0xd03490000053c008215,0x34403430342033c034502c2138316520fe511ba11d505400fb001840b,0x48034c14a40fb001840c,0x30b034c03290fb001840d,0x30102fe05d11cdf22b1000266801a]
private def page22 : Pages := .branch page20 page21
private def page23 : Pages := .branch page19 page22
private def page24 : Pages := .page #[0xb700210011001700b00071100f168012b714a40ac503700b16008a13,0xd00c000000b16008a15,0xb500bb00bf001d00b300b20fc313ec0bab0f00087f02c008b4000c23,0x5200c20b4008b4000c24,0x1b00c2000008b4000c25,0xc40052001b00c300b5001d08b30b400000028c0fc30f000426008c23,0xbf00c50bab0426008c25,0xc1002400c600bb00b700520b150f000fd113ec100f0b40081c000a33,0xc400c708b3081c000a35,0x42004100c1002400b900210eff14a40b150f0016df1680073e000e2b,0xc800c910cf073e000e2d,0x38002b00c4005200bc00bb095b0f0008b30b4019d713ec0a34009233,0x2e00cb1e000a34009234,0xc600cb0fd10a34009235,0x1b00c30009005000bf00be0000028c000001ec0bab03540bb8008803,0x1d00ce0f000bb8008804]
private def page25 : Pages := .page #[0x2b302b511a116b8028a0004f10012,0x4702b502bf004e02b302b212b716b80f9912c811a105420f6401840b,0x4802c114a40f6401840c,0x27002c1023f0f6401840d,0x27a02ba027002c202b8004e03e70a8e023f05401e5d12c80ec8010a0b,0x2bf02c40f990ec8010a0d,0x2b601e302c50150004c02ba217f25801e61254e14930a8e0f6401862b,0x8102c619f00f6401862c,0x27c027b027a02c702bc015005350eb003e70a8c2b71254e0d14010e2b,0x2c502c81e610d14010e2d,0x2c202bf05400f99052d0004d5800a,0x27002c20280005102bf02be023f0540016001ec0f99032e0f9c010203,0x4e02cb12c80f9c010204,0x1dd02cb00000f9c010205,0x27a02c7027002c202c5004e03e70a8c023f05401e6112c80ec8010a0b,0x2cd02ce0f9b0ec8010a0d]
private def page26 : Pages := .branch page24 page25
private def page27 : Pages := .page #[0x301be00000bd8008805,0x7c004e019201bb004401bc0d6b12c80bd10e4201db0acd0f76018223,0x1bd01c10d3e0f76018225,0x1b10197121309351b490002668032,0x1b101ab12130a3a07d90002630032,0x1b1018e01c001b0019701ae121313800bd70d3e09350104093a000c23,0x1ab01c50a3a093a000c24,0x1b01c50000093a000c25,0x1c701ab001b01c601b101b009390a3a0000010012130d3e0642008c23,0x1c001c80bd70642008c25,0x1a601c401bd01bc01c301bb0a4a07d90d3e0acd1b490e421014010c23,0x1ac01ca1dba1014010c24,0x19201ca0bd11014010c25,0x137002401c9018e019901ab0b710f001219138012170a3a08e2000a33,0x1c701cd093908e2000a35,0x1a4015001cc01ac01a501c41d89254e1be51dba031707d90e1a018a33]
private def page28 : Pages := .page #[0x3bf01ab001b03be037402db09db0a3a0000005e12350c880642008c23,0x3aa03c00bf50642008c25,0x3ba03b9030603a70377037608f007fb0c880b931c370cb21056010c23,0x2d303c21d041056010c24,0x3a603c20bf31056010c25,0x3b503ae03c102d2037901ab0c330e42123712ca13a50a3a0a06000a33,0x3bf03c509db0a06000a35,0x3b1038803c402d3037b03b9203d22ce1c491d04064907fb0fa6018a33,0x3ba03c708f00fa6018a35,0x38f003b14141e003214000242003a,0x386003b11eb1e000c14000263003a,0x38f038314141beb07d7000247803a,0x383003b03530016038600131beb1e001d0f1e0011eb07800bd0008e1b,0x35603cc06250bd0008e1d,0x3cd038f03b503ae038303b311f514140c330e421beb152a090c000e2b,0x3b03ce1e00090c000e2c]
private def page29 : Pages := .branch page27 page28
private def page30 : Pages := .branch page26 page29
private def page31 : Pages := .branch page23 page30
private def page32 : Pages := .branch page16 page31
private def page33 : Pages := .page #[0x18028,0x28,0x8028,0x220021001100170020000c0eff168012b714a4077f07800a96008a13,0x10028,0x2400230f000a96008a14,0xd002300000a96008a15,0x10030,0x18048,0x30,0x8030,0x48,0x8048,0x2c002b002a002900280027077f0f00077f0f00167f1680095c009233,0x10048,0x2e002d1e00095c009234]
private def page34 : Pages := .page #[0x137002401c9020401f701ab0b710f001219137c121f0a3a08e6000a33,0x21b0220093d08e6000a35,0x216015001f5021701f901ec1d91254e1bed1db603db07df0e20018a33,0x21802220a400e20018a35,0x1fc003b0f4b1e000eb4000263003a,0x4101fe14a419d1052d000247803a,0x1fe003b0018001601fc001319d11e001c131e000f4b07800b3e008e1b,0x730226040f0b3e008e1d,0x22700410137002401fe01440f4d14a40b710f0019d1164e07b2000e2b,0x2210228122307b2000e2d,0x22502240223015202000150052d0eb403df0adc2a93254e0d0a010e2b,0x216022a1d910d0a010e2d,0x205002e01c90204020201ab1c9d1e001219137c0ab90a3a017e001233,0x21b022c093d017e001235,0x22d002b021b01ab020502040abb0f00093d0a3a1c9d137c0a86009233,0x2e022e1e000a86009234]
private def page35 : Pages := .branch page33 page34
private def page36 : Pages := .page #[0x11c011f092108d0000a35,0x105003b0f191e000ee6000263003a,0x41010814a4198504e1000247803a,0x108003b001800160105001319851e001c131e000f1907800b20008e1b,0x730123040f0b20008e1d,0x124004101190024010801070f2f14a40b6f0f001985165207b0000e2b,0x3b01251e0007b0000e2c,0x120012511f107b0000e2d,0x122012101170116010b011404e10ee602d70ae428b325520bea010e2b,0x11501281d450bea010e2d,0x38002b011c0052010e010d095b0f0009210b401a5b13920a76009233,0x2e012a1e000a76009234,0x11e012a0ff10a76009235,0x3e003d0127003b01100041167f1e0019a11e00187514a4095c00943b,0x124012d0f2f095c00943d,0x1b011b00090050011301120000021e000001ec0bcb03340bce008803]
private def page37 : Pages := .page #[0x3100024031c02d202df01ab0ba90f00122712ca13410a3a09a6000a33,0x31a032009cf09a6000a35,0x30e02e7031f02d302e101ec1edd25061c251d04049707df0e72018a33,0x315032209040e72018a35,0x2e5003b10c51e000d3a000263003a,0x4102e314a41af3064f000247803a,0x2e3003b02fe001602e500131af31e001cdf1e0010c507800b9a008e1b,0x301032605d10b9a008e1d,0x32700410310002402e30312116b14a40ba90f001af3164807f4000e2b,0x3b03281e0007f4000e2c,0x3210328137507f4000e2d,0x32a003b03210329032700241b691e001375160c116b0f0005b8008e2b,0x41032b14a405b8008e2c,0x32503240323031402e802e7064f0d3a056d0a562c0125060f0e010e2b,0x4d032d32a40f0e010e2c,0x30e032d1edd0f0e010e2d]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .branch page35 page38
private def page40 : Pages := .page #[0x1b0099000900500097006e0000033a000001ec0b7d03700b8e008803,0x300a000000b8e008805,0x9c009e00a1001d009a00990fa3143e0b8d0f000805033a0844000c23,0x5200a20b400844000c24,0x1b00a200000844000c25,0xa40052001b00a3009c001d08430b40000002fc0fa30f000426008c23,0xa100a50b8d0426008c25,0x26002400a6009e002200520a950f000fb3143e0eff0b40071c000a33,0xa400a70843071c000a35,0x38002b00a40052009f009e095b0f0008430b401965143e09ec009233,0x2e00a91e0009ec009234,0xa600a90fb309ec009235,0x1b00a30009005000a1006e000002fc000001ec0b8d03700b9e008803,0x1d00ac0f000b9e008804,0x300ac00000b9e008805,0xa8002100110017002600710f5f168012b714a40a9503700ac6008a13]
private def page41 : Pages := .page #[0x4e029f12c80f96010204,0x1dd029f00000f96010205,0x47029702a1004e0295029412b716be0f9512c81197054c0f5e01840b,0x4802a214a40f5e01840c,0x27002a2023f0f5e01840d,0x4c008102a4004802980297149319f0119d14a4217916be0ec6010613,0x1e302a525800ec6010614,0x4702a512b70ec6010615,0x27a029c027002a3029a004e03e70a98023f05461e4b12c80ec2010a0b,0x2a102a80f950ec2010a0d,0x2a701e302a90150004c029c217d25801e57254e14930a980f5e01862b,0x8102aa19f00f5e01862c,0x27c027b027a02ab029e015005350eb003e70a922b5f254e0d14010e2b,0x2a902ac1e570d14010e2d,0x27002a30280005102a102a0023f0546016001ec0f9503320f98010203,0x4e02ae12c80f98010204]
private def page42 : Pages := .branch page40 page41
private def page43 : Pages := .page #[0x19b019a01940152018c015005210eb803130adc29d1254e0c52010e2b,0x19301a01d850c52010e2d,0x3e003d019f003b01910041167f1e0019c91e0018a314a4095c00943b,0x19d01a20f49095c00943d,0x13701990b7112171d89000266802a,0x2401990f0012170317000247802a,0x18e0197138009350a4a0002478032,0x19d003b0f491e000eb6000263003a,0x41019f14a419c90525000247803a,0x1a801a701a5015201a1015005250eb603170adc29d7254e0c58010e2b,0x1a401a91d890c58010e2d,0xa3a000031,0x18e01ab13800a3a1dba0002420032,0x182018e017b001d019701960ff713800bd10f000935020a0936000c23,0x1ab01ad0a3a0936000c24,0x19701ab001b01ae0182001d09350a3a000001040ff70f000642008c23]
private def page44 : Pages := .page #[0x360039e0363101401840d,0x356001606251e0017da000263001a,0x13035307801d0f158f000247801a,0x3a203a103a0004803590358158f17da137714a4239b15681062010613,0x1e303a325801062010614,0x39d03a313b31062010615,0x35e001b0bf300000bf30002668022,0x35e03710bf300600b930002630022,0x1b037100090399035e035d00000060000000f00bf300940bf6008803,0x2db03a80c880bf6008804,0x303a800000bf6008805,0x39c039703a60376036003a7100511a00bf30cb203630b930ffa018223,0x30603ab0c880ffa018225,0x36b0388086022ce15960004d0002a,0x37b0388064922ce0e420004f1002a,0x36903790bdd13a51f83000266802a]
private def page45 : Pages := .branch page43 page44
private def page46 : Pages := .branch page42 page45
private def page47 : Pages := .branch page39 page46
private def page48 : Pages := .page #[0x1d005f0f000a92008804,0x3005f00000a92008805,0x30002f0061001d002a005e0eff14a40a910f00077f05aa0682000c23,0x5200620b400682000c24,0x1b00630009005000610060000004be000001ec0a91046e0b04008803,0x1d00640f000b04008804,0x3006400000b04008805,0x30002f0066001d002a00630eff14a40b030f00077f04be0726000c23,0x5200670b400726000c24,0x2a0052001b00680030001d077f0b400000041a0eff0f000426008c23,0x6600690b030426008c25,0x38002b002a00520031002f095b0f00077f0b40185b14a4095c009233,0x6a006b0f29095c009235,0xa004a0009005000050065095b0b48000001ec000003fc0410008203,0x4006d07800410008204,0x3006d00000410008205]
private def page49 : Pages := .page #[0x258025f0f4f095c00943d,0x2400050016201ec034e0002420002,0x24000090162000001620002478002,0x24202380262005102360261023d05ac016201ec0f3d034e0f6a010203,0x1dd026300000f6a010205,0x47023b0264004e0239023812b716f80f6912c8113305ac0f2e01840b,0x48026514a40f2e01840c,0x2420265023d0f2e01840d,0x4c008102670048023c023b149319f0116b14a4213f16f80ea8010613,0x1e3026825800ea8010614,0x47026812b70ea8010615,0x1c0024b0bd700fa0add0002630022,0x24e001b0d3800000d380002478022,0x1b024b0009005001c00240000000fa000001ec0bd701620bd8008803,0x24e026d0d380bd8008804,0x264004e01e602500242026b0f6912c80bd70d9e023d0add0f78018223]
private def page50 : Pages := .branch page48 page49
private def page51 : Pages := .page #[0x15a015f120b07b2000e2d,0x15c015b015301520147015005110ec403030adc297b254e0c38010e2b,0x15101611d750c38010e2d,0x38002b01560052014a0149095b0f00092f0b401a6d13860a7e009233,0x2e01631e000a7e009234,0x15801630ff50a7e009235,0x3e003d0160003b014c0041167f1e0019bd1e00189714a4095c00943b,0x15e01660f43095c00943d,0x137015a0b71120b1d7d000266802a,0x24015a0f00120b030b000247802a,0x1580164014f001d015601550ff513820bcf0f00092f02100932000c23,0x52016a0b400932000c24,0x1b016a00000932000c25,0x137002401580164015a00520b710f000ff51382120b0b4008e0000a33,0x16c016d093108e0000a35,0x15e003b0f431e000ebc000263003a]
private def page52 : Pages := .page #[0x306035f0c880fec018225,0x31003210ba913751f1f000266802a,0x32303140360034d0361033c056d0a56036304f41f1f11ba0f78010a0b,0x34203620fe50f78010a0d,0x321032903480017031003551375160c13b314a40ba9015a0bc4008a13,0xd036400000bc4008a15,0x35600130365032c03530329062507800bc30eec1d0f160c082c00062b,0x1603661e00082c00062c,0x32103670353001603650013137515d41d0f1e000bc3078005b8008a1b,0x3560368062505b8008a1d,0x35901e30363032e03510314239b25801f5d2396155f0a560fce01862b,0x350036a182e0fce01862c,0x31c01ab12270a3a07ed0002630032,0x2d2031a12ca09cf08fa0002478032,0x31a01ab033f0347031c031709cf0a3a09d90aca122706d80bf4008c0b,0x2d2036e12ca0bf4008c0c]
private def page53 : Pages := .branch page51 page52
private def page54 : Pages := .branch page50 page53
private def page55 : Pages := .page #[0x1b00d40009005000d000cf00000264000001ec0bb703480bc2008803,0x1d00e00f000bc2008804,0x300e000000bc2008805,0xd900db0011001700d200711163166612b714a40b5d03700b6a008a13,0xd00e300000b6a008a15,0xd700de00e2001d00d500d40fdd13b20bc10f0008db026408fe000c23,0x5200e50b4008fe000c24,0x1b00e5000008fe000c25,0xe70052001b00e600d7001d08fd0b40000002420fdd0f000426008c23,0xe200e80bc10426008c25,0xe4002400e900de00d900520b690f000fe713b211630b4008ac000a33,0xe700ea08fd08ac000a35,0x42004100e4002400dc00db0eff14a40b690f0018fd166607a8000e2b,0x3b00ec1e0007a8000e2c,0xeb00ec11a907a8000e2d,0x38002b00e7005200df00de095b0f0008fd0b401a2b13b20a62009233]
private def page56 : Pages := .page #[0x2cf0150027802d3027a01ec1e63254e1bef1d0403e707df0e22018a33,0x2d402e0098a0e22018a35,0x258004101370024025a01440f4f14a40b710f0019d9164e07b2000e2b,0x2df02e2134107b2000e2d,0x2e3003b02df0144025800241af31e001341164e0f4f0f000554008e2b,0x13702e40b710554008e2d,0x27c027b02e102c702d1015005350eb004970a8c2b77254e0d9e010e2b,0x4d02e632a40d9e010e2c,0x2cf02e61e630d9e010e2d,0x230002e01c902d2025e01ab1c9f1e00121912ca0abd0a3a017e001233,0x2d902e909c5017e001235,0x2ea002b02d901ab023002d20b430f0009c50a3a1c9f12ca0acc009233,0x1c902eb12190acc009235,0x3e003d02e3003b02600041167f1e001af31e0018ab14a4095c00943b,0x2e502ed10c5095c00943d,0x2ee004002ec002e003e002b1a211e001ce51e00167f0f000b5a00144b]
private def page57 : Pages := .branch page55 page56
private def page58 : Pages := .page #[0x4801df14a40e0e01840c,0x1c201df02370e0e01840d,0x4c008101e100480080007e149319f0104514a4202318140dee010613,0x20018,0x1e301e225800dee010614,0x4701e212b70dee010615,0x1c0001b0bd700000bd70002668022,0x1c001c60bd701000ad70002630022,0x1de004e01e601cb01c201e70e9912c80bd70da602370ad70f78018223,0x1bd01e80d3e0f78018225,0x13701ce0b71121b1d8d000266802a,0x1d801ab137e0a3a1db80002420032,0x1c901ab12190a3a07df0002630032,0x1d801c7137e09390a440002478032,0x1c901d801c001b001c701c61219137e0bd70d3e09390100093c000c23,0x1ab01ee0a3a093c000c24]
private def page59 : Pages := .page #[0x3bc034706d40aca119e000242000a,0x3df03bc000303a9033f039905bb06d40000009209d900f009dc000203,0x34703e10aca09dc000204,0x903e1000009dc000205,0x3ac039f03de03dd039c03dc03710490009200f0100501821028010203,0x3e003e4119e1028010204,0x1dd03e400001028010205,0x3a003a41377151e00d20004f10012,0xd03e703df03bc03480347000000d205bb06d413b30aca09dc00040b,0x1703e814a409dc00040c,0x3e303e809db09dc00040d,0x39d03a403e603e003a0039f13b3151e1027119e13770490103601840b,0x4803eb14a4103601840c,0x3ac03eb0371103601840d,0x3b803a5166724151d3f0004f4801a,0x3ee001603ea0017035603e71d3f1e0013b714a4062500d2062c008613]
private def page60 : Pages := .branch page58 page59
private def page61 : Pages := .branch page57 page60
private def page62 : Pages := .branch page54 page61
private def page63 : Pages := .branch page47 page62
private def page64 : Pages := .branch page32 page63
private def page65 : Pages := .page #[0xf000e1680095c00040c,0xa000e095b095c00040d,0x8018,0x10018,0x18018,0x140013000d000c0012000f0000078000000780167f1680095c000613,0x18,0x1600151e00095c000614,0x11001512b7095c000615,0x18020,0x20,0x8020,0x1b001a000900080019000200000780000005a4077f0780095c008803,0x10020,0x1d001c0f00095c008804,0x3001c0000095c008805]
private def page66 : Pages := .page #[0x3da040f13b606d4008e2c,0x404040f0c9b06d4008e2d,0x3ec03e6046e102705dd0004d5800a,0x3ed03f213a7151200b40004f10012,0xd0413041203bc03ea03e9000000b405dd06d413b70ac809dc00040b,0x3f7041409e109dc00040d,0x40703f316ed24211d870004f4801a,0x407001616ed1e0007120002e1001a,0x3f00417000d041304160017062b0712000000b41d8714a409b0000613,0x1604181e0009b0000614,0x41600160415041903f004131d871e0013bd1450062b00b40636008613,0xd041a00000636008615,0x41b0417040404100416040d063507120c9b0ce21d87145609f800062b,0x16041c1e0009f800062c,0x409041c142309f800062d,0x41e00161e1b1e0000001e]
private def page67 : Pages := .branch page65 page66
private def page68 : Pages := .page #[0x1c001ef0bd700fe0ad90002630022,0x1f2001b0d3c00000d3c0002478022,0x1b01ef0009005001c001bf000000fe000001ec0bd701660bd8008803,0x1f202120d3c0bd8008804,0x209004e01e601f401e902100ef312c80bd70da202390ad90f78018223,0x21102140d3c0f78018225,0x13701f70b71121f1d91000266802a,0x20401ab137c0a3a1db60002420032,0x20401f0137c093b0a400002478032,0x1c9020401c001f201f001ef1219137c0bd70d3c093b00fe093e000c23,0x1ab02190a3a093e000c24,0x1b02190000093e000c25,0x21b01ab001b021a01c901f2093d0a3a000000fc12190d3c0642008c23,0x204021c137c0642008c24,0x21801ec0211021001f501f40a4007df0d3c0ad91bed0da21016010c23,0x217021e1db61016010c24]
private def page69 : Pages := .branch page67 page68
private def page70 : Pages := .page #[0x105010f0f19095c00943d,0x1b00fc0009005000f400f30000022c000001ec0bc703380bcc008803,0x1d01110f000bcc008804,0x3011100000bcc008805,0x2401070f0016522552000242002a,0xfa01010b6d11d71d45000266802a,0xfa01070b6d16520ae4000263002a,0x2401010f0011d702d7000247802a,0x10101070011001700fa007111d7165212b714a40b6d03700b70008a13,0xd011800000b70008a15,0xff010d0113001d00fd00fc0fed13920bcb0f000913022c0922000c23,0x52011a0b400922000c24,0x1b011a00000922000c25,0x11c0052001b011b00ff001d09210b400000021e0fed0f000426008c23,0x113011d0bcb0426008c25,0x1190024011e010d010100520b6f0f000ff1139211d70b4008d0000a33]
private def page71 : Pages := .page #[0xd030f00000baa008a15,0x30100130310002402fe014405d107800ba90f001cdf164e07b800062b,0x1603111e0007b800062c,0x30401e3030e02e7004c02c7219325801edd250614930a8c0f9a01862b,0x81031319f00f9a01862c,0x2d202d912ca09c509040002478032,0x2d901ab02f502f701c902d609c50a3a09c10ae2121906f80bf2008c0b,0x2d2031612ca0bf2008c0c,0x1c902d2030902db02d902d8121912ca0be50c8809c5007409d0000c23,0x1ab03180a3a09d0000c24,0x1b0318000009d0000c25,0x31a01ab001b031901c902db09cf0a3a0000006a12190c880642008c23,0x309031b0be50642008c25,0x31501ec03060305027802dd090407df0c880b631bef0cec104e010c23,0x2d3031d1d04104e010c24,0x1e6031d0bd7104e010c25]
private def page72 : Pages := .branch page70 page71
private def page73 : Pages := .branch page69 page72
private def page74 : Pages := .page #[0x1b008e000007ce000c25,0x900052001b008f0088001d07cd0b40000003720f890f000426008c23,0x8d00910b6f0426008c25,0x38002b00900052008b008a095b0f0007cd0b4018ff148a0998009233,0x2e00931e000998009234,0x9200930f950998009235,0x1b008f00090050008d006e00000372000001ec0b6f03700b7e008803,0x3009600000b7e008805,0x9200940097001d0090008f0f9514680b7d0f0007cd03720806000c23,0x5200980b400806000c24,0x1b009800000806000c25,0x9a0052001b00990092001d08050b400000033a0f950f000426008c23,0x97009b0b7d0426008c25,0x38002b009a005200950094095b0f0008050b40192d146809c2009233,0x2e009d1e0009c2009234,0x9c009d0fa309c2009235]
private def page75 : Pages := .page #[0x27002850280005102830282023f055a016001ec0f8303440f90010203,0x4e029012c80f90010204,0x1dd029000000f90010205,0x4702880292004e0286028512b716c60f8f12c81189055a0f5801840b,0x48029314a40f5801840c,0x2700293023f0f5801840d,0x4c00810295004802890288149319f0119714a4217116c60ec2010613,0x1e3029625800ec2010614,0x47029612b70ec2010615,0x27a028d02700294028b004e03e70aa2023f054c1e3312c80ebc010a0b,0x29202990f8f0ebc010a0d,0x29801e3029a0150004c028d217925801e4b254e14930aa20f5801862b,0x81029b19f00f5801862c,0x27c027b027a029c028f015005350eb003e70a982b47254e0d14010e2b,0x29a029d1e4b0d14010e2d,0x27002940280005102920291023f054c016001ec0f8f03380f96010203]
private def page76 : Pages := .branch page74 page75
private def page77 : Pages := .page #[0x3e003d018a003b01780041167f1e0019c51e0018a114a4095c00943b,0x18801900f47095c00943d,0x17b001b0bd100000bd10002668022,0x13701840b7112131d85000266802a,0x2401840f0012130313000247802a,0x182018e017b001d0180017f0ff713800bd10f000933020c0936000c23,0x5201950b400936000c24,0x1b019500000936000c25,0x13700240182018e018400520b710f000ff7138012130b4008e2000a33,0x1970198093508e2000a35,0x188003b0f471e000eb8000263003a,0x41018a14a419c50521000247803a,0x18a003b001800160188001319c51e001c131e000f4707800b3a008e1b,0x73019c040f0b3a008e1d,0x19d004101370024018a01440f4914a40b710f0019c5164e07b2000e2b,0x199019e121707b2000e2d]
private def page78 : Pages := .page #[0x386038e11eb09ec00943d,0x3900040038d002e0338002b1bd71e001d091e0017430f000bcc00144b,0x38b03910c0b0bcc00144d,0x35d033e00940108019c0002420002,0x3033e0000010801080002630002,0x35d00090094000000940002478002,0x34d034204f40fe505790004d5800a,0x36f034706d60aca11a0000242000a,0x396036f0003035d033f033e057906d60000009409d9010809da000203,0x34703980aca09da000204,0x360034d0395039403420393036304f4009401080fe5019c1006010203,0x397039a11a01006010204,0x1dd039a00001006010205,0xd0348000013b313b30002668012,0x39d0358039c0397034e034d13b31568100511a012d904f4101401840b,0x48039e14a4101401840c]
private def page79 : Pages := .branch page77 page78
private def page80 : Pages := .branch page76 page79
private def page81 : Pages := .branch page73 page80
private def page82 : Pages := .page #[0x4a004f0b48095c000204,0x30050000001ec01ec0002630002,0xb40000031,0x30002f001f001d002a001a0eff14a4095b0f00077f07800410000c23,0x5200530b400410000c24,0x1b005400090050001f001e00000730000001ec095b05a4099a008803,0x1d00550f00099a008804,0x300550000099a008805,0x30002f0057001d002a00540eff14a409990f00077f073004ae000c23,0x5200580b4004ae000c24,0x1b0059000900500057005600000692000001ec099905660a08008803,0x1d005a0f000a08008804,0x3005a00000a08008805,0x30002f005c001d002a00590eff14a40a070f00077f06920596000c23,0x52005d0b400596000c24,0x1b005e00090050005c005b000005aa000001ec0a0704f80a92008803]
private def page83 : Pages := .page #[0x248024f1db41016010c24,0x137002401c9022f022101ab0b710f001219137a12230a3a08e8000a33,0x24c0251093f08e8000a35,0x245015001f50248022301ec1dd7254e1bed1db403df07df0e20018a33,0x24902530a3c0e20018a35,0x227003b0f4d1e000eb2000263003a,0x41022914a419d50531000247803a,0x229003b001800160227001319d51e001c131e000f4d07800b40008e1b,0x730257040f0b40008e1d,0x258004101370024022901440f4f14a40b710f0019d5164e07b2000e2b,0x2520259122707b2000e2d,0x256025502540247022b015005310eb203e30ad02a9b254e0d10010e2b,0x245025b1dd70d10010e2d,0x230002e01c9022f022d01ab1c9f1e001219137a0abb0a3a017e001233,0x24c025d093f017e001235,0x3e003d025a003b02320041167f1e0019d91e0018a914a4095c00943b]
private def page84 : Pages := .branch page82 page83
private def page85 : Pages := .page #[0x2401440f00164e254e000242002a,0x137013e0b7112031d75000266802a,0x13701440b71164e0adc000263002a,0x24013e0f0012030303000247802a,0x13c0149014f001d013a01390ff313860bcf0f00092902160930000c23,0x5201540b400930000c24,0x1b015400000930000c25,0x1560052001b0155013c001d092f0b40000002100ff30f000426008c23,0x14f01570bcf0426008c25,0x137002401580149013e00520b710f000ff5138612030b4008dc000a33,0x1560159092f08dc000a35,0x142003b0f3b1e000ec4000263003a,0x41014514a419b50511000247803a,0x145003b001800160142001319b51e001c131e000f3b07800b34008e1b,0x73015d040f0b34008e1d,0x15e004101370024014501440f4314a40b710f0019b5164e07b2000e2b]
private def page86 : Pages := .page #[0x301001605d11e00182e000263001a,0x1302fe07801cdf155f000247801a,0x3010013000d034a02fe001705d107800000019c1cdf14a4095c000613,0x348035213b3095c000615,0x3530016034800170301034a1d0f1e0013b314a405d1019c0626008613,0x13035407800626008614,0xd035400000626008615,0x3510350034e0048034f0343155f182e12d914a422b116521018010613,0x1e3035725801018010614,0x344035713831018010615,0x309001b0be500000be50002668022,0x30903190be5006a0b7b0002630022,0x1b03190009033e030903080000006a000001080be500a20bf4008803,0x2db035c0c880bf4008804,0x3035c00000bf4008805,0x342033c035a031e030b035b0fe511ba0be50cb603290b7b0fec018223]
private def page87 : Pages := .branch page85 page86
private def page88 : Pages := .branch page84 page87
private def page89 : Pages := .page #[0x300ce00000bb8008805,0xc800210011001700c1007110cf168012b714a40b1503700b5e008a13,0xd00d100000b5e008a15,0xc600cc00d0001d00c400c30fd113cc0bb70f0008b3028c08dc000c23,0x5200d30b4008dc000c24,0x1b00d3000008dc000c25,0xd50052001b00d400c6001d08db0b40000002640fd10f000426008c23,0xd000d60bb70426008c25,0xd2002400d700cc00c800520b5d0f000fdd13cc10cf0b400888000a33,0xd500d808db0888000a35,0x42004100d2002400ca00210eff14a40b5d0f00180d1680079a000e2b,0x3b00da1e00079a000e2c,0xd900da1163079a000e2d,0x38002b00d5005200cd00cc095b0f0008db0b401a0513cc0a4e009233,0x2e00dd1e000a4e009234,0xd700dd0fdd0a4e009235]
private def page90 : Pages := .page #[0x27c027b027a02c702c9015005350eb003e70a8c2b75254e0d14010e2b,0x2cf02d01e630d14010e2d,0x12ca010031,0x2d201ab12ca0a3a1d040002420032,0x2d2024c12ca093f098a0002478032,0x24c01ab000a004a01c90004093f0a3a095b0b48121907800bd2008c0b,0x2d202d512ca0bd2008c0c,0x1c902d201c0024e024c024b121912ca0bd70d38093f00fa09c6000c23,0x1ab02d70a3a09c6000c24,0x1b02d7000009c6000c25,0x2d901ab001b02d801c9024e09c50a3a0000007412190d380642008c23,0x2d202da12ca0642008c24,0x2d401ec026c026b02780277098a07df0d380add1bef0d9c1018010c23,0x2d302dc1d041018010c24,0x137002401c902d2025201ab0b710f00121912ca12270a3a097c000a33,0x2d902de09c5097c000a35]
private def page91 : Pages := .branch page89 page90
private def page92 : Pages := .page #[0x1a601cf0a4a0e1a018a35,0x19d004101370024019f01440f4914a40b710f0019c9164e07b2000e2b,0x1ce01d1121b07b2000e2d,0x1a801a701d0015201aa015005250eb603cf0adc29e1254e0cfc010e2b,0x1a401d31d890cfc010e2d,0x1b7002e01c9018e01ba01ab1c931e00121913800a910a3a017e001233,0x1c701d50939017e001235,0x1d6002b01c701ab01b7018e0ab70f0009390a3a1c9313800a82009233,0x2e01d71e000a82009234,0x1c901d712190a82009235,0x1bf0050016601ec03520002420002,0x1bf00090166000001660002478002,0x1c2007d01db0051007c01da02370738016601ec0d6b03520e9a010203,0x28000,0x1dd01dc00000e9a010205,0x47007e01de004e007f007d12b718140e9912c80f4707380e0e01840b]
private def page93 : Pages := .page #[0x3c603ce13e1090c000e2d,0x3d0003b03c603cf03cd03ae1ced1e0013e114f411f50e420670008e2b,0x38f03d114140670008e2c,0x3b503d10c330670008e2d,0x3cb03ca03c803b70389038807d70c1406b507bc2f1b22ce1016010e2b,0x3c903d432141016010e2c,0x3b103d4203d1016010e2d,0x3d3038f0390004003d0003d12a314141bd71e001ced1e0003d8000e53,0x3b03d71e0003d8000e54,0x39203d803d0003b0390038f17d71a281ced1e001bd714140a4a00943b,0x4003d91e000a4a00943c,0x3d303d912a30a4a00943d,0x3a90399009200f001820002420002,0x30399000000f000f00002630002,0x3a900090092000000920002478002,0x39f039c0490100505bb0004d5800a]
private def page94 : Pages := .branch page92 page93
private def page95 : Pages := .branch page91 page94
private def page96 : Pages := .branch page88 page95
private def page97 : Pages := .branch page81 page96
private def page98 : Pages := .page #[0x18030,0x30002d0eff095c009235,0x40,0x10040,0x18040,0x31002e00340033002c0032185b1e00167f1e00077f0780095c001243,0x2b00350f00095c001244,0x8040,0x3700350000095c001245,0x10038,0x18050,0x38,0x8038,0x50,0x8050,0x3e003d003c003b003a0039167f1e00167f1e00167f1680095c00943b]
private def page99 : Pages := .page #[0x1c9022e12190a86009235,0x3e003d0229003b02070041167f1e0019d51e0018a714a4095c00943b,0x22702310f4d095c00943d,0x2130050016401ec03500002420002,0x21300090164000001640002478002,0x215020b0234005102090233023b060a016401ec0ef303500f3e010203,0x1dd023500000f3e010205,0x47020e0236004e020c020b12b717340f3d12c810d3060a0ef801840b,0x48023714a40ef801840c,0x2150237023b0ef801840d,0x4c008102390048020f020e149319f0113314a4210317340e88010613,0x1e3023a25800e88010614,0x47023a12b70e88010615,0x1c0021a0bd700fc0adb0002630022,0x21d001b0d3a00000d3a0002478022,0x1b021a0009005001c00213000000fc000001ec0bd701640bd8008803]
private def page100 : Pages := .branch page98 page99
private def page101 : Pages := .page #[0x1d012f0f000bce008804,0x3012f00000bce008805,0x2401260f0016502550000242002a,0x11901200b6f11f11d61000266802a,0x11901260b6f16500ae0000263002a,0x2401200f0011f102f1000247802a,0x1200126001100170119007111f1165012b714a40b6f03700b72008a13,0xd013600000b72008a15,0x11e012b0131001d011c011b0ff1138a0bcd0f000921021e092a000c23,0x5201380b40092a000c24,0x1b01380000092a000c25,0x13a0052001b0139011e001d09290b40000002160ff10f000426008c23,0x131013b0bcd0426008c25,0x1370024013c012b012000520b710f000ff3138a11f10b4008da000a33,0x13a013d092908da000a35,0x124003b0f2f1e000ed0000263003a]
private def page102 : Pages := .page #[0x2ec002e031c02d202ea01ab1ce51e00122712ca0b430a3a01e0001233,0x31a033009cf01e0001235,0x331002b031a01ab02ec02d20baf0f0009cf0a3a1ce512ca0ad0009233,0x31c033212270ad0009235,0x2f0003d032a003b02ee0041169d1e001b691e001a2114a4097400943b,0x4003341e00097400943c,0x3270334116b097400943d,0x33600400333002e02f0002b1adf1e001cf71e00169d0f000b9400144b,0x33103370baf0b9400144d,0x30802f400a2018602280002420002,0x302f40000018601860002630002,0x308000900a2000000a20002478002,0x31702f706d80ae211ba000242000a,0x2ca03170003030802f502f4052d06d8000000a209c1018609da000203,0x2f7033d0ae209da000204,0x9033d000009da000205]
private def page103 : Pages := .branch page101 page102
private def page104 : Pages := .branch page100 page103
private def page105 : Pages := .page #[0xd00af00000ac6008a15,0xa600aa00ae001d00a400a30fb314140b9d0f00084302fc0880000c23,0x5200b10b400880000c24,0x1b00b100000880000c25,0xb30052001b00b200a6001d087f0b40000002c00fb30f000426008c23,0xae00b40b9d0426008c25,0xb0002400b500aa00a800520ac50f000fc314140f5f0b400790000a33,0xb300b6087f0790000a35,0x42004100b00024003c00210eff14a40ac50f00167f168006d0000e2b,0xb700b8100f06d0000e2d,0x38002b00b3005200ab00aa095b0f00087f0b40199f14140a14009233,0x2e00ba1e000a14009234,0xb500ba0fc30a14009235,0x1b00b20009005000ae00ad000002c0000001ec0b9d03620bac008803,0x1d00bd0f000bac008804,0x300bd00000bac008805]
private def page106 : Pages := .page #[0x1dd02ae00000f98010205,0x4702a602b0004e02a402a312b716ba0f9712c8119d05460f6201840b,0x4802b114a40f6201840c,0x27002b1023f0f6201840d,0x4c008102b3004802a702a6149319f011a114a4217d16ba0ec8010613,0x1e302b425800ec8010614,0x4702b412b70ec8010615,0x27a02ab027002b202a9004e03e70a92023f05421e5712c80ec6010a0b,0x2b002b70f970ec6010a0d,0x2b601e302b80150004c02ab217f25801e5d254e14930a920f6201862b,0x8102b919f00f6201862c,0x27c027b027a02ba02ad015005350eb003e70a8e2b6b254e0d14010e2b,0x2b802bb1e5d0d14010e2d,0x27002b20280005102b002af023f0542016001ec0f9703300f9a010203,0x4e02bd12c80f9a010204,0x1dd02bd00000f9a010205]
private def page107 : Pages := .branch page105 page106
private def page108 : Pages := .page #[0x18e01af13800642008c24,0x17b01af0bd10642008c25,0x370036019701ab0034018e000005a409350a3a167f13800642009033,0x1b101b212130642009035,0x18f002e01b1018e003801ab1a771e0012131380095b0a3a014c001233,0x19701b40935014c001235,0x1b5002b019701ab018f018e0a810f0009350a3a1a7713800a80009233,0x1b101b612130a80009235,0x1b7002e01b3003301b500361c931e0018551e000a8105a40a92001243,0x2b01b80f000a92001244,0x3701b800000a92001245,0x1b001ae0d3e01040e420002420022,0x17b01ae0bd101040acd0002630022,0x1b0001b0d3e00000d3e0002478022,0x1b01ae00090050017b017a00000104000001ec0bd1032e0bd8008803,0x1b001be0d3e0bd8008804]
private def page109 : Pages := .page #[0x37b036b03ac039f03af039706490860037104901f8311a01038010a0b,0x39c03b010051038010a0d,0x3560013036903ae035303ad062507800bdd0e421d0f159608d600062b,0x1603b21e0008d600062c,0x37903b3035300160369001313a5152a1d0f1e000bdd0780060e008a1b,0x35603b40625060e008a1d,0x3a501e303b1038803a2036b24152580203d22ce158f0860101e01862b,0x3a103b617da101e01862c,0x37b03b60649101e01862d,0x37401ab12350a3a07fb0002630032,0x2d2037212ca09d908f00002478032,0x37201ab033f03470374036f09d90a3a09d90aca123506d60bf6008c0b,0x2d203bb12ca0bf6008c0c,0x37402d203aa02db03720371123512ca0bf50c8809d9006009dc000c23,0x1ab03bd0a3a09dc000c24,0x1b03bd000009dc000c25]
private def page110 : Pages := .branch page108 page109
private def page111 : Pages := .branch page107 page110
private def page112 : Pages := .branch page104 page111
private def page113 : Pages := .page #[0xa004a00110017006f0025095b0b4812b714a4040f046a0410008213,0x4007007800410008214,0x18001600110017001400711c131e0012b714a4000003700410008613,0xd007200000410008615,0x1b0068000900500066006e0000041a000001ec0b0303700b46008803,0x3007400000b46008805,0x2a0052000a004a006a0004077f0b40095b0b480f2907800b62008c0b,0x6f0076040f0b62008c0d,0x77002f0075001d002a00680f7114a40b450f00077f041a077c000c23,0x5200780b40077c000c24,0x38002b002a0052006c002f095b0f00077f0b40188514a4095c009233,0x77007a0f71095c009235,0x6f000a040f095b0d6b000266800a,0x6f004a040f0b480738000263000a,0x710017037014a418140002420012,0x710011037012b70f470002478012]
private def page114 : Pages := .page #[0x26c026f0d380f78018225,0x2540247027002660245004e03e30ad0023f05761dd712c80ea2010a0b,0x26402710f690ea2010a0d,0x26a01e302720150004c0247215f25801e0b254e14930ad00f3a01862b,0x81027319f00f3a01862c,0x22f024c137a093f0a3a0002478032,0x27501ec026c026b01f502500a3a07df0d380add1bed0d9e1018010c23,0x24802761db41018010c24,0x1e602760bd71018010c25,0x272015002780248025401ec1e0b254e1bef1db403e307df0e22018a33,0x27502790a3a0e22018a35,0x258003b0f4f1e000eb0000263003a,0x41025a14a419d90535000247803a,0x27c027b027a0274025c015005350eb003e70ab62ae7254e0d14010e2b,0x272027d1e0b0d14010e2d,0x26e0050016001ec034c0002420002]
private def page115 : Pages := .branch page113 page114
private def page116 : Pages := .page #[0x41016014a419bd0519000247803a,0x160003b00180016015e001319bd1e001c131e000f4307800b36008e1b,0x730171040f0b36008e1d,0x172004101370024016001440f4514a40b710f0019bd164e07b2000e2b,0x16e0173121107b2000e2d,0x170016f016901520162015005190ebc030b0adc29ad254e0c48010e2b,0x16801751d7d0c48010e2d,0x3e003d0174003b01670041167f1e0019c31e00189f14a4095c00943b,0x17201770f45095c00943d,0x1b016b00090050014f014e0000020e000001ec0bcf03300bd2008803,0x1d01790f000bd2008804,0x3017900000bd2008805,0x137016e0b7112111d83000266802a,0x24016e0f0012110311000247802a,0x1580164017b001d016c016b0ff513820bd10f000931020e0934000c23,0x52017e0b400934000c24]
private def page117 : Pages := .page #[0x31c02d2035e02db031a0319122712ca0bf30c8809cf006a09da000c23,0x1ab03700a3a09da000c24,0x1b0370000009da000c25,0x37201ab001b0371031c02db09d90a3a0000006012270c880642008c23,0x35e03730bf30642008c25,0x36d036c0306035b031f031e08fa07ed0c880b7b1c250cb61052010c23,0x2d303751d041052010c24,0x35a03750be51052010c25,0x369032c037402d2032101ab0bdd0eec123512ca13750a3a09cc000a33,0x372037809d909cc000a35,0x363032e037702d30323036c1f5d23961c371d04056d07ed0f44018a33,0x36d037a08fa0f44018a35,0x335003b148c1e00328c000242003a,0x327003b116b1e000c94000263003a,0x335032a148c1b6906dd000247803a,0x32a003b03530016032700131b691e001d0f1e00116b07800bb6008e1b]
private def page118 : Pages := .branch page116 page117
private def page119 : Pages := .branch page115 page118
private def page120 : Pages := .page #[0x2e00ef1e000a62009234,0xe900ef0fe70a62009235,0x1b00e60009005000e200e100000242000001ec0bc1033e0bc8008803,0x1d00f20f000bc8008804,0x300f200000bc8008805,0x2400ed0f0016582558000242002a,0xe400eb0b6911a91d13000266802a,0xe400ed0b6916580aee000263002a,0x2400eb0f0011a902a9000247802a,0xeb00ed0011001700e4007111a9165812b714a40b6903700b6e008a13,0xd00f900000b6e008a15,0xe900f000f4001d00e700e60fe7139e0bc70f0008fd02420914000c23,0x5200fb0b400914000c24,0x1b00fb00000914000c25,0xfd0052001b00fc00e9001d09130b400000022c0fe70f000426008c23,0xf400fe0bc70426008c25]
private def page121 : Pages := .page #[0x2ea02ef0b430b5a00144d,0x2d6004a06f80b481240000242000a,0x2d6000a06f8095b0263000247800a,0x2ca02d60003026e000a0050052d06f800000160095b01ec09c2000203,0x4a02f30b4809c2000204,0x902f3000009c2000205,0xd02c002ca02d60011004a0000028a052d06f812b70b4809c200040b,0x1702f614a409c200040c,0x2f502f609c109c200040d,0x2f502f702f8001702ca02c009c10ae2138314a4052d028a050a008213,0x2d602f906f8050a008214,0x4702b502cd02f102c302c212b716b80f9b124011a305400f6401840b,0x2f202fb02630f6401840d,0x730013000d02fa00180017040f0780000001ee1c1314a4095c000613,0x2f802fd1383095c000615,0x2fe001602f80017007302fa1cdf1e00138314a4040f01ee05d2008613]
private def page122 : Pages := .branch page120 page121
private def page123 : Pages := .page #[0x1b01ee0000093c000c25,0x1f001ab001b01ef01c901b0093b0a3a000000fe12190d3e0642008c23,0x1d801f1137e0642008c24,0x1ed01ec01bd01e701cc01cb0a4407df0d3e0ad71be50da61016010c23,0x1eb01f31db81016010c24,0x1e601f30bd71016010c25,0x137002401c901d801ce01ab0b710f001219137e121b0a3a08e4000a33,0x1f001f6093b08e4000a35,0x1ea015001f501eb01d001ec1d8d254e1bed1db803cf07df0e20018a33,0x1ed01f80a440e20018a35,0x4101d214a419cd0529000247803a,0x1d2003b00180016019d001319cd1e001c131e000f4907800b3c008e1b,0x7301fb040f0b3c008e1d,0x1fc00410137002401d201440f4b14a40b710f0019cd164e07b2000e2b,0x1f701fd121f07b2000e2d,0x1fa01a701f9015201d4015005290eb603db0adc2a85254e0d06010e2b]
private def page124 : Pages := .page #[0xd03ef0000062c008615,0x3b803a103ed004803a503a4166717da13a714a42415151e106e010613,0x1e303f12580106e010614,0x39d03f113b3106e010615,0x3aa001b0bf500000bf50002668022,0x3aa03be0bf5005e0b970002630022,0x3df03bc03aa02db03e303be05bb06d40bf50c8809db005e09e2000223,0x1b03f6000009e2000225,0x3e603e003f403c303ac03f51027119e0bf50cae03710b970ffc018223,0x30603f80c880ffc018225,0x3b703d507bc21fe14dc0004d0002a,0x3b703b107bc203d0c410004d5802a,0x3c803b703f903ec03b103e006b507bc0373046e203d119e1068010a0b,0x3d503fc21fe1068010a0c,0x3e603fc10271068010a0d,0x3f0001303fb03d203ee03fa062b07800c410da41d3f14dc096200062b]
private def page125 : Pages := .branch page123 page124
private def page126 : Pages := .branch page122 page125
private def page127 : Pages := .branch page119 page126
private def page128 : Pages := .branch page112 page127
private def page129 : Pages := .branch page97 page128
private def page130 : Pages := .branch page64 page129
private def data1 : Reader 11 := page130.read (by decide)
private def assumptions1 : List (Fact 11) := [(.bound 6 (.pos .x) 1440),(.bound 6 (.pos .x) 1309),(.bound 6 (.pos .y) 2405)]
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
private theorem part1_528 : Segment initial assumptions1 data1 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part1_576 : Segment initial assumptions1 data1 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part1_624 : Segment initial assumptions1 data1 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part1_672 : Segment initial assumptions1 data1 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part1_720 : Segment initial assumptions1 data1 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part1_768 : Segment initial assumptions1 data1 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part1_816 : Segment initial assumptions1 data1 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part1_864 : Segment initial assumptions1 data1 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part1_912 : Segment initial assumptions1 data1 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part1_960 : Segment initial assumptions1 data1 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part1_1008 : Segment initial assumptions1 data1 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem leaf1 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 6) (.pos .x) 1440) (hl2 : Upper (p 6) (.pos .x) 1309) (hl3 : Upper (p 6) (.pos .y) 2405) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=1055) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 (append_segment part1_144 part1_192))) (append_segment (append_segment part1_240 (append_segment part1_288 part1_336)) (append_segment part1_384 (append_segment part1_432 part1_480)))) (append_segment (append_segment (append_segment part1_528 part1_576) (append_segment part1_624 (append_segment part1_672 part1_720))) (append_segment (append_segment part1_768 (append_segment part1_816 part1_864)) (append_segment part1_912 (append_segment part1_960 part1_1008))))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> assumption
private def page131 : Pages := .page #[0xd03c10000146e146e0002630012,0xd03ff03f80004001103bb000002360571078012b70b16095c00040b,0x3c10401146e095c00040c,0x4703c403fe03f903be03bd12b716500fc7129611e104da0fa601840b,0x4000403146e0fa601840c,0x3cc040302530fa601840d,0x3e6001607381e002538000242001a,0x7303e6000d03ff03c203c1040f0738000002361c49146e0994000613,0x1604071e000994000614,0x11040712b70994000615,0x3d200810405040003c503c4156f19f011f9146e21a116500ef8010613,0x406040a25380ef8010614,0x47040a12b70ef8010615,0x3ca001b0bdd00000bdd0002668022,0x3ca03d60bdd00f40ae90002630022,0x3d9001b0d3600000d360002478022]
private def page132 : Pages := .branch page0 page131
private def page133 : Pages := .page #[0x4a605ff0d320bea008804,0x305ff00000bea008805,0x5e905bf05fe04a805ba05b90ff711660be50d5e02c90b95100a018223,0x5f106020458100a018224,0x4d306020d32100a018225,0x5c905c005f91ff112f50004f4802a,0x5c905d405f9214c0da80004f1002a,0x5c205d10be91444085a000263002a,0x5c90607060405f105c005bf05f9085a02d704581ff111661008010a0b,0x5d40608214c1008010a0c,0x5e906080ff71008010a0d,0x60505d105ef05f605c205ea12f51444130314440be9018c0bec008a13,0xd060b00000bec008a15,0x5fc05f3060a05d405c40607226725021fff214c161d085a103201862b,0x5c9060d05f9103201862d,0x5d901ab13720a3a1dac0002420032]
private def page134 : Pages := .branch page3 page133
private def page135 : Pages := .branch page132 page134
private def page136 : Pages := .page #[0xd04fe04f80004001104c7000001fa0595078012b70b0c095c00040b,0x4cd05001460095c00040c,0x4704d004fd04dd04ca04c912b7161a0fdb1214122304ae0fc401840b,0x4ff050214600fc401840c,0x4d80502027f0fc401840d,0x4eb0016071e1e00251e000242001a,0x7304eb000d04fe04ce04cd040f071e000001fa1c57146009a6000613,0x1605061e0009a6000614,0x11050612b709a6000615,0x4e20081050404ff04d104d015c719f01243146021c5161a0f1e010613,0x5050509251e0f1e010614,0x47050912b70f1e010615,0x4fd04dd049204a804d804d70fdb12140bdf0d5e027f0b030fc8018223,0x503050c049c0fc8018224,0x4d3050c0d320fc8018225,0x4e504de05cb1fb112bf0004f4802a]
private def page137 : Pages := .branch page5 page136
private def page138 : Pages := .page #[0x2fa027b02f802f002db02ef07dd0eb004bf09a42b9324160dbc010e2b,0x2f9030031340dbc010e2c,0x2f203001edd0dbc010e2d,0x2ee003d02ff003b02ec02eb18dd1e001bc91e001a1b13340ad600943b,0x4003031e000ad600943c,0x2fc03030fb10ad600943d,0x305004002df002e02ee002b1a871e001d511e0018dd0f000b7c00144b,0x2dd03060d850b7c00144d,0x2f402fe0bbb149e08e2000263002a,0x2f80308027002c202f2004e04bf08e2023f05401edd12c80f9a010a0b,0x2cd03090f9b0f9a010a0d,0x2f602fe0011001702f402c01267149e12b714a40bbb028a0bc8008a13,0xd030b00000bc8008a15,0x30c002402d2022f02f601ab0bc70f0012cb137a12670a3a0932000a33,0x24c030d093f0932000a35,0x30a030102d7024802f802d41f3523781c251db404bf08910f4a018a33]
private def page139 : Pages := .page #[0x6fa06c606e506ec06b006e0132b1436137314340bef00fe0bf4008a13,0xd070000000bf4008a15,0x6f206e906ff06c806b206fc235f24ea204520fe165f0846104e01862b,0x6bd07020633104e01862d,0x6cd01ab13660a3a1da00002420032,0x6cd06b6136609630a020002478032,0x2d206cd06f406b806b606f312cb13660c090d28096300a40978000c23,0x1b070600000978000c25,0x70701ab001b06f302d206b809770a3a000000a412cb0d280642008c23,0x6cd070813660642008c24,0x70502d406f606f806bb06ba0a0208910d280c371c410d521052010c23,0x704070a1da01052010c24,0x6f5070a0c091052010c25,0x6ff06c8070c070406bd02d4204520fe1c5b1da0063308911050018a33,0x705070d0a021050018a35,0x6c906d0300312da1d290002a8803a]
private def page140 : Pages := .branch page138 page139
private def page141 : Pages := .branch page137 page140
private def page142 : Pages := .branch page135 page141
private def page143 : Pages := .page #[0x45200090154000001540002478002,0x449044304bc0fcf05890004d5800a,0x481000400030452000a04400589078000000154095b01b6095c000203,0x44704820b10095c000204,0x45504490480047f04430442025d04bc015401b60fcf02c20fd6010203,0x45a0484127a0fd6010204,0x1dd048400000fd6010205,0x44a044d1209163602160004f10012,0x47044d0486045a044a044912b716360fd5127a120904bc0fb601840b,0x4450488146c0fb601840c,0x4550488025d0fb601840d,0x46e001607321e002532000242001a,0x73046e000d048704090408040f0732000002161c4b146c0998000613,0x16048c1e000998000614,0x11048c12b70998000615,0x45f0081048a0445044e044d159319f01213146c21b716360f06010613]
private def page144 : Pages := .branch page9 page143
private def page145 : Pages := .page #[0x67f0040067c002e0630002b1cd51e001d611e0019870f000bf000144b,0x67906800da30bf000144d,0x306360000013401340002630002,0x65200090140000001400002478002,0x642065b043a11220aae0004d0000a,0x656065b02e51122071e0004f1000a,0x642063a043a0ffd05e10004d5800a,0x6860685000306520637063605e1071e000001400993013409a6000203,0x68406870aae09a6000204,0x90687000009a6000205,0x656064206830682063a063902e5043a014001340ffd0146100c010203,0x65b068a1122100c010204,0x1dd068a0000100c010205,0x643064c12e1153e012e0004f10012,0xd06400000132713270002668012,0xd06470000143e143e0002630012]
private def page146 : Pages := .branch page10 page145
private def page147 : Pages := .branch page144 page146
private def page148 : Pages := .page #[0x54e055a0be3144e086a000263002a,0x5520580057d0571054c054b05e5086a02bb04741fd111b20ffa010a0b,0x55d058121820ffa010a0c,0x56b05810fe90ffa010a0d,0x57905730583055d0550058021f7250e1fe3218215f7086a102601862b,0x552058405e5102601862d,0x4e302d404d3057c04a904a80a2808910d320b791c2f0d5e1050010c23,0x57a05860be11050010c25,0x583055d058704a0055202d41fe321821c311dae05e50891101a018a33,0x4e305880a28101a018a35,0x55e003b2f411e0011410002a1803a,0x560003b12ee1e0030ee000242003a,0x58a003b11411e000cbe000263003a,0x560055b12ee1c7f0991000247803a,0x55b003b05760016058a05581c7f1e001c691e001141070e0be4008e1b,0x560058e12ee0be4008e1c]
private def page149 : Pages := .branch page12 page148
private def page150 : Pages := .page #[0x16037f1e00098e000614,0x11037f12b7098e000615,0x35a0081037d037803520351152b19f011c71478218716780edc010613,0x37e0382253e0edc010614,0x47038212b70edc010615,0x1b024b0009037301c0026e000000fa000001d40bd701600bda008803,0x24e03850d380bda008804,0x3038500000bda008805,0x376037101e602d60270026b0fa912b00bd70d66023f0add0f82018223,0x26c03880d380f82018225,0x35e0369056f22840e8a0004f1002a,0x35803660bd31472089e000263002a,0x35e038b0389037c03560371056f089e024904f01f4d12b00fba010a0b,0x376038c0fa90fba010a0d,0x35c03660011038003580377127b147212b714720bd302620bd6008a13,0xd038e00000bd6008a15]
private def page151 : Pages := .branch page149 page150
private def page152 : Pages := .branch page147 page151
private def page153 : Pages := .branch page142 page152
private def page154 : Pages := .page #[0x402043f0b12095c000204,0x4130404043c043b03fe03fd025904c8015801ba0fc702ce0fd0010203,0x43e044112920fd0010204,0x1dd044100000fd0010205,0x405040b11f9164002220004f10012,0xd04080000146c146c0002630012,0xd0444043d00040011040200000222057f078012b70b12095c00040b,0x4080446146c095c00040c,0x47040b0443043e0405040412b716400fcf129211f904c80fb001840b,0x4450448146c0fb001840c,0x413044802590fb001840d,0x42e001607361e002536000242001a,0x41b0081044a0445040c040b157f19f01209146c21af16400f00010613,0x44b044c25360f00010614,0x47044c12b70f00010615,0x3ca041f0bdd00f20aeb0002630022]
private def page155 : Pages := .branch page17 page154
private def page156 : Pages := .page #[0x637063e0993099400040d,0x63c05fb063a060905f205f11303157a0ffd114412bb0458100a01840b,0x63d06411444100a01840c,0x604064102d7100a01840d,0x620001606fa1e0024fa000242001a,0x5f9001604cf1e001930000263001a,0x5f90620000d063b05f705f604cf06fa0000015e1cbf144409c2000613,0x1606461e0009c2000614,0x6400646132709c2000615,0x64800160640064705f9063b1ce91e001327143e04cf015e051e008613,0xd06490000051e008615,0x60e06450643063d05fc05fb162b193012e114442267157a0fbc010613,0x644064b24fa0fbc010614,0x63c064b13030fbc010615,0x60306160bb10d5c00d40004d00022,0x601001b0be900000be90002668022]
private def page157 : Pages := .branch page18 page156
private def page158 : Pages := .branch page155 page157
private def page159 : Pages := .page #[0x47053e12b70f30010615,0x1b04a30009052f045304d5000000ee000001a80bdf01520be2008803,0x4a605410d320be2008804,0x3054100000be2008805,0x5320513049204a8050e050d0fe111e00bdf0d5e02950b2b0fdc018223,0x5380544048a0fdc018224,0x4d305440d320fdc018225,0x51a051405d91fc112cd0004f4802a,0x51a052505d921a20de40004f1002a,0x51605220be114520870000263002a,0x51a0549054605380514051305d9087002a9048a1fc111e00ff0010a0b,0x525054a21a20ff0010a0c,0x532054a0fe10ff0010a0d,0x54705220011053c0516053312cd145212b714520be101de0be4008a13,0xd054d00000be4008a15,0x540053a054c05250518054921e725141fd121a215e10870101e01862b]
private def page160 : Pages := .branch page20 page159
private def page161 : Pages := .page #[0x40033f1e000aee00943c,0x338033f0fdf0aee00943d,0x341004002df002e0321002b1acd1e001d511e0019110f000b9000144b,0x2dd03420d850b9000144d,0x2c3032811a31698027a0004f10012,0xd03250000148c148c0002630012,0xd034402ca00040011004a0000027a052d078012b70b48095c00040b,0x3250346148c095c00040c,0x47032802cd004e02c302c212b716980f9b12c811a305400f7201840b,0x3450348148c0f7201840c,0x2700348023f0f7201840d,0x337001607481e002548000242001a,0x337032607481c2b14e3000247801a,0x730337000d034403260325040f07480000027a1c2b148c0988000613,0x16034d1e000988000614,0x11034d12b70988000615]
private def page162 : Pages := .page #[0x6f8070b0c370d4e008a0004d00022,0x6f8001b0c3700000c370002c58022,0x741001b0c3700000c370002668022,0x709001b0d2400000d240002478022,0x72e06fe0742070b06f906f8103d10dc0c370d4e030d0c37104e018223,0x736074403e2104e018224,0x74307440d24104e018225,0x6ff0717204514300c150002a1802a,0x74707170c151430081a000263002a,0x70e07480746073606ff06fe064d081a032903e2204510dc1038010a0b,0x719074920e01038010a0c,0x72e0749103d1038010a0d,0x74b0719072e074a070e0736207520e0103d10a8064d03e20348018a0b,0x746074c03290348018a0d,0x73f0738074b07190703074823ad24e2207520e01681081a105e01862b,0x739074e184c105e01862c]
private def page163 : Pages := .branch page161 page162
private def page164 : Pages := .branch page160 page163
private def page165 : Pages := .branch page158 page164
private def page166 : Pages := .page #[0x489048604b60fd5058f0004d5800a,0x4950489048004bf04860485026904b6015401b40fd502a40fd8010203,0x49a04c1124a0fd8010204,0x1dd04c100000fd8010205,0x48a04901213162c020c0004f10012,0xd048d0000146814680002630012,0xd04c404c00004001104470000020c058f078012b70b10095c00040b,0x48d04c61468095c00040c,0x47049004c3049a048a048912b7162c0fd7124a121304b60fba01840b,0x4c504c814680fba01840c,0x49504c802690fba01840d,0x4b1001607281e002528000242001a,0x7304b1000d04c4048e048d040f07280000020c1c4f146809a0000613,0x1604cc1e0009a0000614,0x1104cc12b709a0000615,0x49f008104ca04c50491049015a919f01223146821bd162c0f0e010613]
private def page167 : Pages := .branch page24 page166
private def page168 : Pages := .page #[0x67e003b12de1e0030de000242003a,0x6bf003b11d71e000c28000263003a,0x67e06be12de1cf90a1b000247803a,0x6be003b069a001606bf06721cf91e001d111e0011d706f20bf4008e1b,0x67e06c312de0bf4008e1c,0x6bf067e06b006aa06be067411d712de0bef0d7c1cf9143a09ca000e2b,0x3b06c51e0009ca000e2c,0x6c206c106bd06ab067706760a1b0c280633084c2fd721180fe0010e2b,0x6c006c730de0fe0010e2c,0x6ae06c720230fe0010e2d,0x67c002e02d2067b067901ab1d611e0012cb136a0da30a3a0446001233,0x6b606ca09630446001235,0x6cb002b06b601ab067c067b0da90f0009630a3a1d61136a0a9a009233,0x2e06cc1e000a9a009234,0x2d206cc12cb0a9a009235,0x681003d06be003b067f067e19931e001cf91e001cd512de0b2600943b]
private def page169 : Pages := .branch page25 page168
private def page170 : Pages := .branch page167 page169
private def page171 : Pages := .page #[0x5a305be0ff11000010a0d,0x5bb059105a805ae054e05a412eb144a12df144a0be301a20bea008a13,0xd05c100000bea008a15,0x5b405ac05c00594058505bd2205250a1ff12166160b0866102c01862b,0x58905c305f1102c01862d,0x2d2047805b704a604a404a312cb13740be50d32094b00ee0950000c23,0x1ab05c50a3a0950000c24,0x1b05c500000950000c25,0x5c00594058704a0058902d41ff121661c311dae05f108911022018a33,0x4e305c80a281022018a35,0x595003b2f6b1e00116b0002a1803a,0x597003b12ea1e0030ea000242003a,0x5ca003b116b1e000c94000263003a,0x597059212ea1c9109a7000247803a,0x592003b05af001605ca058f1c911e001c951e00116b070a0be8008e1b,0x59705ce12ea0be8008e1c]
private def page172 : Pages := .branch page27 page171
private def page173 : Pages := .page #[0x73039d000d03b803810380040f073a0000024c1c4514720992000613,0x1603c01e000992000614,0x1103c012b70992000615,0x391008103be03b903840383155919f011e11472219316620eea010613,0x3bf03c3253a0eea010614,0x4703c312b70eea010615,0x387001b0bd900000bd90002668022,0x38703930bd900f80ae10002630022,0x1b0393000903b403870386000000f8000001c00bd9015e0bde008803,0x24e03c80d380bde008804,0x303c800000bde008805,0x3b703b203c602d6038903c70fbb129c0bd90d6602490ae10f8c018223,0x26c03cb0d380f8c018225,0x39803a3057b22780e7e0004f1002a,0x38f03a00bd5146e0898000263002a,0x39803ce03cc03bd038d03b2057b0898025304da1f63129c0fc0010a0b]
private def page174 : Pages := .branch page172 page173
private def page175 : Pages := .branch page170 page174
private def page176 : Pages := .branch page165 page175
private def page177 : Pages := .branch page153 page176
private def page178 : Pages := .page #[0x1b041e00000948000c25,0x42001ab001b041f02d203d909470a3a000000f212cb0d360642008c23,0x3f0042113760642008c24,0x41d02d4040f040e03dc03db0a3008910d360ae91c270d64104e010c23,0x41c04231db0104e010c24,0x40d04230bdd104e010c25,0x419041402d203f003de01ab0bd70e6e12cb137612850a3a0944000a33,0x420042609470944000a35,0x41703eb0425041c03e002d41f8b22621c2b1db0058508910fc6018a33,0x41d04280a300fc6018a35,0x3ec003b2e271e0010270002a1803a,0x42a003b10271e000dd8000263003a,0x3ab03e9130e1c19090b000247803a,0x3e9003b04090016042a03e61c191e001c4b1e00102707380bd8008e1b,0x3ab042d130e0bd8008e1c,0x42a03ab0419041403e903e81027130e0bd70e6e1c19146c0994000e2b]
private def page179 : Pages := .branch page33 page178
private def page180 : Pages := .page #[0x5dc061f12e60bec008e1c,0x61b05dc060c0606061a05d1118f12e60beb0da81ca9144409c2000e2b,0x3b06211e0009c2000e2c,0x605062112f509c2000e2d,0x61e061d0619060705d505d409c30c700609085a2f8f214c0fb4010e2b,0x61c062430e60fb4010e2c,0x60a06241fff0fb4010e2d,0x5da002e02d205d905d701ab1d591e0012cb13720d950a3a0446001233,0x612062709550446001235,0x628002b061201ab05da05d90d9b0f0009550a3a1d5913720a92009233,0x2e06291e000a92009234,0x2d2062912cb0a92009235,0x5df003d0623003b05dd05dc197d1e001cb71e001c8512e60b1e00943b,0x40062c1e000b1e00943c,0x61b062c118f0b1e00943d,0x62e0040062b002e05df002b1cad1e001d5d1e00197d0f000bec00144b]
private def page181 : Pages := .branch page34 page180
private def page182 : Pages := .branch page179 page181
private def page183 : Pages := .page #[0x4f3051f12f60be2008e1c,0x51b04f30516051004ee04ed10e712f60be10dfc1c57145809ae000e2b,0x3b05211e0009ae000e2c,0x50f052112bf09ae000e2d,0x51e051d051a051104f104f009610d1805d908782ee721c60f54010e2b,0x51c052430f60f54010e2c,0x51405241fc10f54010e2d,0x4f6003d0523003b04f404f319591e001c6d1e001bc112f60b0e00943b,0x4005271e000b0e00943c,0x51b052710e70b0e00943d,0x52900400479002e04f6002b1bf51e001d571e0019590f000bd200144b,0x4b9052a0d910bd200144d,0x304fa000001b001b00002630002,0x50304fd049c0fdb059f0004d5800a,0x52d0004000304d5000a04fa059f078000000152095b01b0095c000203,0x501052e0b04095c000204]
private def page184 : Pages := .branch page36 page183
private def page185 : Pages := .page #[0x31f004002df002e0307002b1ac11e001d511e0019010f000b8c00144b,0x2dd03200d850b8c00144d,0x315001607601e002560000242001a,0x315001807601c1314b3000247801a,0x730315000d02c000180017040f07600000028a1c1314a40974000613,0x1603241e000974000614,0x11032412b70974000615,0x323008102c3004802b602b514b319f011a314a4217f16b80ec8010613,0x322032725600ec8010614,0x310031b050f22f40ef20004f1002a,0x30c03180bc7148c08c4000263002a,0x310032a027002c2030a004e050f08c4023f05401f3512c80fa6010a0b,0x2cd032b0f9b0fa6010a0d,0x30e031800110325030c02c01271148c12b7148c0bc7028a0bd0008a13,0xd032d00000bd0008a15,0x32e032902d2022f030e01ab0bcf0ef212cb137a12710a3a093a000a33]
private def page186 : Pages := .page #[0x6d3003d070f003b06d106d0199d1e001d291e001cfd12da0b2a00943b,0x4007201e000b2a00943c,0x710072012030b2a00943d,0x6de000900dc000000dc0002850002,0x306db000000d200d20002630002,0x723000900dc000000dc0002478002,0x6e706fe03fe10dc0a6c0004d0000a,0x6f906fe030d10dc06e60004f1000a,0x6e706df03fe102306130004d5800a,0x72807270003072306dc06db061306e6000000dc09b900d209d0000203,0x72607290a6c09d0000204,0x90729000009d0000205,0x6f906e70725072406df06de030d03fe00dc00d2102300dc103e010203,0x6fe072c10dc103e010204,0x1dd072c0000103e010205,0x6e806f1133314d600d00004f10012]
private def page187 : Pages := .branch page185 page186
private def page188 : Pages := .branch page184 page187
private def page189 : Pages := .branch page182 page188
private def page190 : Pages := .page #[0x47801ab13740a3a1dae0002420032,0x4780463137409490a2a0002478032,0x2d20478045304220463046212cb13740bdf0d34094900f0094c000c23,0x1ab04a20a3a094c000c24,0x1b04a20000094c000c25,0x4a401ab001b04a302d20422094b0a3a000000ee12cb0d340642008c23,0x47804a513740642008c24,0x4a102d404500493046604650a2a08910d340aef1c2d0d601050010c23,0x4a004a71dae1050010c24,0x49204a70bdf1050010c25,0x49b047304a904a0046802d41fa322181c2f1dae05a508910fe4018a33,0x4a104aa0a2a0fe4018a35,0x474003b2e871e0010870002a1803a,0x47b003b13021e003102000242003a,0x4ac003b10871e000d78000263003a,0x47b047113021c2b0929000247803a]
private def page191 : Pages := .branch page40 page190
private def page192 : Pages := .page #[0x65506680bdb0d5800be0004d00022,0x653001b0bef00000bef0002668022,0x666001b0d2c00000d2c0002478022,0x1b06a00009068806530652000000be000001080bef01400bf4008803,0x66606a30d2c0bf4008804,0x306a300000bf4008805,0x68c065b06a1066806560655100b11220bef0d5802e50bdb1024018223,0x69406a6041a1024018224,0x6a206a60d2c1024018225,0x66b065c061d200d13150004f4802a,0x66b0676061d21180d7c0004f1002a,0x65e06740bed143a084c000263002a,0x66b06ab06a80694065c065b061d084c02f7041a200d11221018010a0b,0x67606ac21181018010a0c,0x68c06ac100b1018010a0d,0x6a9067406920699065e068d1315143a134b143a0bed012e0bf0008a13]
private def page193 : Pages := .branch page41 page192
private def page194 : Pages := .branch page191 page193
private def page195 : Pages := .page #[0x9059e00000970000205,0x57d05710565059b056b056a02bb0474015001a20fe901c80ff2010203,0x58205a111880ff2010204,0x1dd05a100000ff2010205,0x5720578128715ce01a20004f10012,0xd05750000144e144e0002630012,0xd05a4059d059c0011056f000001a205bb076612b70af6097000040b,0x57505a6144e097000040c,0x5a005a6096f097000040d,0x47057805a305820572057112b715ce0ff11188128704740fe801840b,0x5a505a9144e0fe801840c,0x57d05a902bb0fe801840d,0x58f0016070a1e00250a000242001a,0x73058f000d05a405760575040f070a000001a21c69144e09b6000613,0x1605ad1e0009b6000614,0x5a805ad12df09b6000615]
private def page196 : Pages := .branch page43 page195
private def page197 : Pages := .page #[0x3b039f1e000992000e2c,0x396039f127f0992000e2d,0x39b039a0398038b036a036908f90e1c057b089e2ddb22840e98010e2b,0x39903a231100e98010e2c,0x38d03a21f630e98010e2d,0x2df002e02d2022f02dd01ab1d511e0012cb137a0d850a3a0446001233,0x39403a509410446001235,0x3a6002b039401ab02df022f0d870f0009410a3a1d51137a0a88009233,0x2e03a71e000a88009234,0x2d203a712cb0a88009235,0x36f003d03a1003b036d036c19171e001c111e001ad313100af200943b,0x4003aa1e000af200943c,0x39e03aa0fe50af200943d,0x3ac004003a9002e036f002b1ad71e001d531e0019170f000b9200144b,0x3a603ad0d870b9200144d,0x30373000001d401d40002630002]
private def page198 : Pages := .branch page196 page197
private def page199 : Pages := .branch page194 page198
private def page200 : Pages := .branch page189 page199
private def page201 : Pages := .page #[0x3f00420137609470a2e0002478032,0x2d203f0045304220420041f12cb13760bdf0d34094700f2094a000c23,0x1ab04610a3a094a000c24,0x1b04610000094a000c25,0x46002d40450044f042504240a2e08910d340aeb1c2b0d621050010c23,0x41c04641db01050010c24,0x40d04640bdd1050010c25,0x45b04320466041c042902d41f9522401c2d1db0059508910fd4018a33,0x46004670a2e0fd4018a35,0x433003b2e591e0010590002a1803a,0x437003b130a1e00310a000242003a,0x469003b10591e000da6000263003a,0x4370430130a1c1f0915000247803a,0x430003b040900160469042e1c1f1e001c4b1e00105907360bd8008e1b,0x437046d130a0bd8008e1c,0x4690437045d0457043003e81059130a0bd90e541c1f146c099a000e2b]
private def page202 : Pages := .branch page48 page201
private def page203 : Pages := .page #[0x619065f0609103a01862d,0x62a01ab136e0a3a1da80002420032,0x62a0612136e09550a180002478032,0x2d2062a065306140612064e12cb136e0bef0d30095500d4095e000c23,0x1b06630000095e000c25,0x66401ab001b064e02d20614095d0a3a000000d412cb0d300642008c23,0x62a0665136e0642008c24,0x66202d406500655061706160a1808910d300bdb1c350d5c1050010c23,0x66106671da81050010c24,0x64f06670be91050010c25,0x65c062506690661061902d4200d21321c391da8060908911036018a33,0x662066a0a181036018a35,0x626062d2fb312e21cd10002a8803a,0x626003b2fb31e0011b30002a1803a,0x62d003b12e21e0030e2000242003a,0x66d003b11b31e000c4c000263003a]
private def page204 : Pages := .branch page49 page203
private def page205 : Pages := .branch page202 page204
private def page206 : Pages := .page #[0x40055f1e000b1200943c,0x553055f11150b1200943d,0x56100400479002e052b002b1c271e001d571e0019630f000bda00144b,0x4b905620d910bda00144d,0x3052f000001a801a80002630002,0x54200090150000001500002478002,0x5380532048a0fe105ab0004d5800a,0x566000400030542000a052f05ab078000000150095b01a8095c000203,0x53605670afe095c000204,0x5460538056505640532053102a9048a015001a80fe101fe0fea010203,0x54b056911b20fea010204,0x1dd056900000fea010205,0x539053f126515e401be0004f10012,0xd053c0000145214520002630012,0xd056c0566000400110536000001be05ab078012b70afe095c00040b,0x53c056e1452095c00040c]
private def page207 : Pages := .branch page51 page206
private def page208 : Pages := .page #[0x338003b0fdf1e000e20000263003a,0x340033b13121c0108ef000247803a,0x33b003b034f0016033803371c011e001c3f1e000fdf07480bd4008e1b,0x340036213120bd4008e1c,0x730362040f0bd4008e1d,0x364034003580353033b033a0fe313120bd30eaa1c011478098e000e2b,0x3b03651e00098e000e2c,0x35c0365127b098e000e2d,0x3610360035e0354033e033d08ef0e20056f08a82db722a20e8e010e2b,0x35f036831120e8e010e2c,0x35603681f4d0e8e010e2d,0x343003d0367003b0341034019151e001c091e001acd13120af000943b,0x40036b1e000af000943c,0x364036b0fe30af000943d,0x36d004002df002e0343002b1ad31e001d511e0019150f000b9200144b,0x2dd036e0d850b9200144d]
private def page209 : Pages := .page #[0x721075c12d61d690a93000247803a,0x760075f075b074f071a07190a930bc0067f07ee303f20e01020010e2b,0x75e076130d61020010e2c,0x74b076120751020010e2d,0x763075e074b07620760074f309530d6207520b60a9307ee0464018e2b,0x75f07640bc00464018e2c,0x75b0764067f0464018e2d,0x72d0009009e0000009e0002850002,0x3072a0000009c009c0002630002,0x7670009009e0000009e0002478002,0x746073607690768072e072d032903e2009e009c103d009e1058010203,0x74a076a10a81058010204,0x1dd076a00001058010205,0xd07340000139f139f0002668012,0xd073b0000142e142e0002630012,0x76d073e076c074a07370736139f14a8105710a8135f03e2106601840b]
private def page210 : Pages := .branch page208 page209
private def page211 : Pages := .branch page207 page210
private def page212 : Pages := .branch page205 page211
private def page213 : Pages := .page #[0xd04df00000be0008a15,0x4d104cb04de04b6049f04db21c525281fb121ee15a90884100e01862b,0x4ab04e105b9100e01862d,0x47804a41374094b0a280002478032,0x4de04b604a904a004ab02d41fb121ee1c2f1dae05b908910ff4018a33,0x4e304e40a280ff4018a35,0x4b7003b2eb71e0010b70002a1803a,0x4bb003b12fc1e0030fc000242003a,0x4e6003b10b71e000d48000263003a,0x4bb04b412fc1c3d0941000247803a,0x4b4003b04ce001604e604b11c3d1e001c571e0010b707280bde008e1b,0x4bb04ea12fc0bde008e1c,0x4e604bb04e004da04b404b310b712fc0bdf0e1a1c3d146009a8000e2b,0x3b04ec1e0009a8000e2c,0x4d904ec12af09a8000e2d,0x4e904e804e504db04b704b609410d4805cb08842eb721ee0f36010e2b]
private def page214 : Pages := .branch page55 page213
private def page215 : Pages := .page #[0x260004002df002e003e002b18ab1e001d511e00167f0f000abe00144b,0x2dd02e00d850abe00144d,0x2e1003d025a003b0260004118431e0019d91e0018ab14a40a8800943b,0x4002e21e000a8800943c,0x25802e20f4f0a8800943d,0x2e4004002df002e02e1002b19d71e001d511e0018430f000b4000144b,0x2dd02e50d850b4000144d,0x25802e301370024025a01440f4f13780b710f0019d9164e08ea000e2b,0x3b02e71e0008ea000e2c,0x25202e7122708ea000e2d,0x2e6003d02e9003b02e402e318c51e001b111e0019d713780acc00943b,0x4002ea1e000acc00943c,0x25802ea0f4f0acc00943d,0x2ec004002df002e02e6002b1a1b1e001d511e0018c50f000b5800144b,0x2dd02ed0d850b5800144d,0x2402e80f0015162416000242002a]
private def page216 : Pages := .page #[0x695069e1309150800fe0004f10012,0xd06920000134b134b0002668012,0xd06990000143a143a0002630012,0xd06e006d906d8069206d7000000fe05f90704134b0a8c09ba00040b,0x69906e3143a09ba00040c,0x6dc06e309b909ba00040d,0x6e1069e06df06ad06950694134b1508102311001309041a103c01840b,0x6e206e6143a103c01840c,0x6a806e602f7103c01840d,0x6c4001606ea1e0024ea000242001a,0x69c001605671e001898000263001a,0x69c06c4000d06e0069a0699056706ea000000fe1d11143a09cc000613,0x1606eb1e0009cc000614,0x6e506eb137309cc000615,0x6ed001606e506ec069c06e01d3f1e0013731434056700fe05b4008613,0xd06ee000005b4008615]
private def page217 : Pages := .branch page215 page216
private def page218 : Pages := .branch page214 page217
private def page219 : Pages := .page #[0x3059f0000018601860002630002,0x5b60009014c0000014c0002478002,0x5ba05bf02c91166074e0004f1000a,0x5aa05a304660ff105c50004d5800a,0x5e305e2000305b605a0059f05c5074e0000014c096f01860982000203,0x5a705e40ade0982000204,0x905e400000982000205,0x5ba05aa05e105e005a305a202c90466014c01860ff101960ff8010203,0x5bf05e711660ff8010204,0x1dd05e700000ff8010205,0x5ab05b312a315bc018c0004f10012,0xd05a8000012df12df0002668012,0xd05ae0000144a144a0002630012,0xd05ea05e305e205a805a70000018c05c5074e12df0ade098200040b,0x5ae05ed144a098200040c,0x5e605ed0981098200040d]
private def page220 : Pages := .branch page58 page219
private def page221 : Pages := .page #[0x3d403df0a360fbc018a35,0x3a4003b2dfb1e000ffb0002a1803a,0x3ab003b130e1e00310e000242003a,0x3e1003b0ffb1e000e04000263003a,0x3ab03a1130e1c110903000247803a,0x3a1003b03c2001603e1039d1c111e001c491e000ffb073a0bd6008e1b,0x3ab03e5130e0bd6008e1c,0x3e103ab038f03cd03a103a00ffb130e0bd50e7e1c11146e0994000e2b,0x3b03e71e000994000e2c,0x3de03e712850994000e2d,0x3e403e303e003ce03a403a309030e04058508982dfb22780eac010e2b,0x3e203ea310e0eac010e2c,0x3d003ea1f7b0eac010e2d,0x3a9002e02d203a803a601ab1d531e0012cb13780d870a3a0446001233,0x3d703ed09450446001235,0x3ee002b03d701ab03a903a80d8b0f0009450a3a1d5313780a8a009233]
private def page222 : Pages := .branch page220 page221
private def page223 : Pages := .branch page218 page222
private def page224 : Pages := .branch page212 page223
private def page225 : Pages := .branch page200 page224
private def page226 : Pages := .branch page177 page225
private def page227 : Pages := .page #[0x1b03d6000903fb03ca03c9000000f4000001ba0bdd015a0bde008803,0x3d904100d360bde008804,0x3fe03f9040d03db03cc040e0fc712960bdd0d6402530ae90f90018223,0x40f04120d360f90018225,0x3e003eb058522620e6e0004f1002a,0x38f03e80bd5146c0896000263002a,0x3e004150413040403d003f905850896025904c81f7b12960fc4010a0b,0x3fe04160fc70fc4010a0d,0x3de03e800110408038f03ff1285146c12b7146c0bd502360bd8008a13,0xd041800000bd8008a15,0x40c0406041703eb03d2041521af25381f8b2262156f08960ffa01862b,0x3e0041a05850ffa01862d,0x3f001ab13760a3a1db00002420032,0x3f003d7137609450a300002478032,0x2d203f003ca03d903d703d612cb13760bdd0d36094500f40948000c23,0x1ab041e0a3a0948000c24]
private def page228 : Pages := .branch page65 page227
private def page229 : Pages := .page #[0x5d905c71372094f0a220002478032,0x2d205d9060104a605c705fd12cb13720be90d32094f00e40956000c23,0x1b061100000956000c25,0x61201ab001b05fd02d204a609550a3a000000e412cb0d320642008c23,0x5d9061313720642008c24,0x61002d404d30603058704a80a2208910d320bb11c310d5e1050010c23,0x60f06151dac1050010c24,0x5fe06150be51050010c25,0x60a05d40617060f05c902d41fff214c1c351dac05f90891102c018a33,0x61006180a22102c018a35,0x5d505dc2f8f12e61ca90002a8803a,0x5d5003b2f8f1e00118f0002a1803a,0x5dc003b12e61e0030e6000242003a,0x61b003b118f1e000c70000263003a,0x5dc061a12e61ca909c3000247803a,0x61a003b05f70016061b05cf1ca91e001cbf1e00118f07020bec008e1b]
private def page230 : Pages := .branch page68 page229
private def page231 : Pages := .branch page228 page230
private def page232 : Pages := .page #[0x4e504f005cb21c60dfc0004f1002a,0x4e004ed0bdf14580878000263002a,0x4e50511050e050304de04dd05cb08780295049c1fb112140fe6010a0b,0x4f0051221c60fe6010a0c,0x4fd05120fdb0fe6010a0d,0x50f04ed0011050704e004fe12bf145812b7145a0bdf01fa0be2008a13,0xd051500000be2008a15,0x50b0505051404f004e2051121d5251e1fc121c615c70878101601862b,0x4e5051705cb101601862d,0x51404f004a904a004e502d41fc121c61c2f1dae05cb08911002018a33,0x4e305190a281002018a35,0x4f1003b2ee71e0010e70002a1803a,0x4f3003b12f61e0030f6000242003a,0x51b003b10e71e000d18000263003a,0x4f304ee12f61c570961000247803a,0x4ee003b05080016051b04eb1c571e001c5d1e0010e7071e0be2008e1b]
private def page233 : Pages := .branch page70 page232
private def page234 : Pages := .page #[0x275030f0a3a0f4a018a35,0x304003b132a1e00312a000242003a,0x2fc003b0fb11e000e4e000263003a,0x30402ff132a1bc9089f000247803a,0x2ff003b0018001602fc00131bc91e001c131e000fb107800bca008e1b,0x3040314132a0bca008e1c,0x730314040f0bca008e1d,0x3160304030c002402ff02fe0fd9132a0bc70f001bc9149e0974000e2b,0x3b03171e000974000e2c,0x30e031712710974000e2d,0x31303120310030803020301089f0e4e050f08e22c9923780e36010e2b,0x311031a312a0e36010e2c,0x30a031a1f350e36010e2d,0x307003d0319003b0305030419011e001be51e001a87132a0ae800943b,0x40031d1e000ae800943c,0x316031d0fd90ae800943d]
private def page235 : Pages := .page #[0x6c9003b30031e0012030002a1803a,0x6d0003b12da1e0030da000242003a,0x710003b12031e000bfc000263003a,0x6d0070f12da1d290a4f000247803a,0x70f003b06ed0016071006c41d291e001d3f1e00120306ea0bf8008e1b,0x6d0071412da0bf8008e1c,0x71006d0070106fb070f06c6120312da0bf30d641d29143609d0000e2b,0x3b07161e0009d0000e2c,0x7130712070e06fc06c906c80a4f0bfc064d0846300320fe0ffa010e2b,0x711071830da0ffa010e2c,0x6ff071820450ffa010e2d,0x6ce002e02d206cd06cb01ab1d651e0012cb13660da90a3a0446001233,0x707071b09770446001235,0x71c002b070701ab06ce06cd0dbd0f0009770a3a1d6513660aa4009233,0x2e071d1e000aa4009234,0x2d2071d12cb0aa4009235]
private def page236 : Pages := .branch page234 page235
private def page237 : Pages := .branch page233 page236
private def page238 : Pages := .branch page231 page237
private def page239 : Pages := .page #[0x48b048f25320f06010614,0x47048f12b70f06010615,0x453001b0bdf00000bdf0002668022,0x45304620bdf00f00aef0002630022,0x486045a04920465045504930fd5127a0bdf0d60025d0aef0f9e018223,0x45004940d340f9e018225,0x468045b05a51f95129d0004f4802a,0x468047305a522180e380004f1002a,0x45d04700bd91466088c000263002a,0x468049804950489045b045a05a5088c026904b61f95127a0fce010a0b,0x473049922180fce010a0c,0x48604990fd50fce010a0d,0x49604700011048d045d0487129d146612b714680bd902160bdc008a13,0xd049c00000bdc008a15,0x491048b049b0473045f049821bd25321fa322181593088c100401862b,0x468049e05a5100401862d]
private def page240 : Pages := .branch page74 page239
private def page241 : Pages := .page #[0xd068d06860685064006840000012e05e1071e13270aae09a600040b,0x6470690143e09a600040c,0x689069009a509a600040d,0x68e064c068c065b064306421327153e100b112212e1043a102401840b,0x68f0693143e102401840c,0x656069302e5102401840d,0x672001606f21e0024f2000242001a,0x64a0016051d1e0018e2000263001a,0x64a0672000d068d06480647051d06f20000012e1ce9143e09c6000613,0x1606981e0009c6000614,0x6920698134b09c6000615,0x69a001606920699064a068d1d111e00134b143a051d012e0568008613,0xd069b00000568008615,0x66006970695068f064d064c164318e21309143e22bf153e0fea010613,0x696069d24f20fea010614,0x68e069d13270fea010615]
private def page242 : Pages := .branch page75 page241
private def page243 : Pages := .branch page240 page242
private def page244 : Pages := .page #[0x58a0560054e057f055b055a114112ee0be30dce1c7f144e09b6000e2b,0x3b05901e0009b6000e2c,0x57e059012db09b6000e2d,0x58d058c05890580055e055d09910cbe05f1086a2f4121820f88010e2b,0x58b059330ee0f88010e2c,0x58305931fe30f88010e2d,0x563003d0592003b05610560196b1e001c911e001c2712ee0b1600943b,0x4005961e000b1600943c,0x58a059611410b1600943d,0x59800400479002e0563002b1c571e001d571e00196b0f000be200144b,0x4b905990d910be200144d,0x30568000001a201a20002630002,0x57d058202bb118807660004f1000a,0x571056b04740fe905bb0004d5800a,0x59d059c00030542000a056805bb076600000150095b01a20970000203,0x56f059e0af60970000204]
private def page245 : Pages := .branch page77 page244
private def page246 : Pages := .page #[0x384037e038d0369035a038b2193253e1f632284152b089e0fea01862b,0x35e0390056f0fea01862d,0x2d2022f0387024e024c024b12cb137a0bd90d38093f00fa0942000c23,0x1ab03920a3a0942000c24,0x1b039200000942000c25,0x38f038a02d2022f035c01ab0bd50e8a12cb137a127b0a3a093e000a33,0x39403950941093e000a35,0x38d036902d70248035e02d41f6322841c251db4056f08910fb6018a33,0x27503970a3a0fb6018a35,0x36c003b13101e003110000242003a,0x364003b0fe31e000e1c000263003a,0x36c036713101c0908f9000247803a,0x367003b03810016036403631c091e001c451e000fe3073e0bd6008e1b,0x36c039c13100bd6008e1c,0x73039c040f0bd6008e1d,0x39e036c038f038a036703660fe513100bd50e8a1c0914720992000e2b]
private def page247 : Pages := .branch page245 page246
private def page248 : Pages := .branch page243 page247
private def page249 : Pages := .branch page238 page248
private def page250 : Pages := .page #[0x422001b0d3400000d340002478022,0x1b041f0009044003ca0411000000f2000001b60bdd01580be0008803,0x42204510d340be0008804,0x3045100000be0008805,0x443043e040d04240413044f0fcf12920bdd0d6202590aeb0f92018223,0x45004540d340f92018225,0x429041705951f8b12910004f4802a,0x4290432059522400e540004f1002a,0x41903e80bd7146c0894000263002a,0x4290458045504490417043e05950894025d04bc1f8b12920fc6010a0b,0x432045922400fc6010a0c,0x44304590fcf0fc6010a0d,0x45603e800110408041904441291146c12b7146c0bd702220bda008a13,0xd045c00000bda008a15,0x44e044b045b0432041b045821b725361f952240157f08940ffe01862b,0x429045e05950ffe01862d]
private def page251 : Pages := .branch page82 page250
private def page252 : Pages := .page #[0x614001b0d3000000d300002478022,0x1b064e0009063606010600000000d4000001340be901480bf0008803,0x61406510d300bf0008804,0x3065100000bf0008805,0x63a0609064f0616060406030ffd11440be90d5c02d70bb11016018223,0x6420654043a1016018224,0x65006540d301016018225,0x619060a06091fff13050004f4802a,0x6190625060921320d940004f1002a,0x60c06220beb143e0852000263002a,0x619065906560642060a06090609085202e5043a1fff11441010010a0b,0x625065a21321010010a0c,0x63a065a0ffd1010010a0d,0x657062206400647060c063b1305143e1327143e0beb015e0bee008a13,0xd065d00000bee008a15,0x64d0644065c0625060e065922bf24fa200d2132162b0852103a01862b]
private def page253 : Pages := .branch page83 page252
private def page254 : Pages := .branch page251 page253
private def page255 : Pages := .page #[0x51a054f05d9101e01862d,0x54c052504a904a0051a02d41fd121a21c2f1dae05d90891100e018a33,0x4e305510a28100e018a35,0x526003b2f151e0011150002a1803a,0x528003b12f21e0030f2000242003a,0x553003b11151e000cea000263003a,0x528052312f21c6d097b000247803a,0x523003b053d0016055305201c6d1e001c651e00111507140be4008e1b,0x528055712f20be4008e1c,0x5530528054e054805230522111512f20be30de41c6d145209b2000e2b,0x3b05591e0009b2000e2c,0x547055912cd09b2000e2d,0x55605550552054905260525097b0cea05e508702f1521a20f70010e2b,0x554055c30f20f70010e2c,0x54c055c1fd10f70010e2d,0x52b003d055b003b0529052819631e001c7f1e001bf512f20b1200943b]
private def page256 : Pages := .branch page85 page255
private def page257 : Pages := .page #[0x34c0081034a034502b6032814e319f011b1148c217f16980ed0010613,0x34b035025480ed0010614,0x47035012b70ed0010615,0x332033d054d22a20eaa0004f1002a,0x32e033a0bcf147808a8000263002a,0x332035402700349032c004e054d08a8023f051a1f4112c80fb2010a0b,0x2cd03550f9b0fb2010a0d,0x330033a0011034e032e03441279147812b714780bcf027a0bd4008a13,0xd035700000bd4008a15,0x352034b0356033d034c0354218725481f4d22a214e308a80fde01862b,0x3320359054d0fde01862d,0x358035302d2022f033001ab0bd30eaa12cb137a12790a3a093c000a33,0x24c035b093f093c000a35,0x356033d02d70248033202d41f4d22a21c251db4054d08910faa018a33,0x275035d0a3a0faa018a35,0x340003b13121e003112000242003a]
private def page258 : Pages := .page #[0x74d074e0671105e01862d,0x71e01ab135c0a3a1d960002420032,0x71e0707135c097709e40002478032,0x2d2071e074107090707074012cb135c0c370d240977008a09a2000c23,0x1b0753000009a2000c25,0x75401ab001b074002d2070909a10a3a0000008a12cb0d240642008c23,0x71e0755135c0642008c24,0x75202d407430745070c070b09e408910d240c6b1c5b0d4e1054010c23,0x75107571d961054010c24,0x74207570c371054010c25,0x74b071907590751074d02d4207520e01c8b1d96067108911064018a33,0x752075a09e41064018a35,0x71a0721303f12d61d690002a8803a,0x71a003b303f1e00123f0002a1803a,0x721003b12d61e0030d6000242003a,0x75d003b123f1e000bc0000263003a]
private def page259 : Pages := .branch page257 page258
private def page260 : Pages := .branch page256 page259
private def page261 : Pages := .branch page254 page260
private def page262 : Pages := .page #[0x4cb04cf25280f0e010614,0x4704cf12b70f0e010615,0x45304a30bdf00ee0af10002630022,0x4a6001b0d3200000d320002478022,0x1b04a30009048304530452000000ee000001b40bdf01540be0008803,0x4a604d40d320be0008804,0x4c3049a049204a8049504d20fd7124a0bdf0d5e02690af10fb2018223,0x4c904d604ae0fb2018224,0x4d304d60d320fb2018225,0x4ab049b05b91fa312af0004f4802a,0x4ab04b605b921ee0e1a0004f1002a,0x49d04b30bdb14600884000263002a,0x4ab04db04d804c9049b049a05b90884027f04ae1fa3124a0fda010a0b,0x4b604dc21ee0fda010a0c,0x4c304dc0fd70fda010a0d,0x4d904b3001104cd049d04c412af146012b714600bdb020c0be0008a13]
private def page263 : Pages := .branch page89 page262
private def page264 : Pages := .page #[0x27c027b027a02c702c9015005350eb003e70a8c2b75254e0d14010e2b,0x2cf02d01e630d14010e2d,0x12cb018031,0x2d2024c12cb093f1c0b0002668032,0x2d201ab12cb0a3a08910002630032,0x27502d4026c026b02d302770a3a08910d380add1c0b0d9c104e010c23,0x24802d51db4104e010c24,0x1e602d50bd7104e010c25,0x2cf015002d70248027a02d41e63254e1c251db403e708910e44018a33,0x27502d80a3a0e44018a35,0x27c027b02d902c702d1015005350eb004090a8c2b77254e0d30010e2b,0x2cf02da1e630d30010e2d,0x230002e02d2022f025e01ab1c9f1e0012cb137a0abd0a3a0446001233,0x24c02dc093f0446001235,0x2dd002b024c01ab0230022f0d850f00093f0a3a1c9f137a0a86009233,0x2d202de12cb0a86009235]
private def page265 : Pages := .page #[0x4006cf1e000b2600943c,0x6bf06cf11d70b2600943d,0x6d1004006ce002e0681002b1cfd1e001d651e0019930f000bf400144b,0x6cb06d20da90bf400144d,0x68b00090116000001160002850002,0x306880000010801080002630002,0x6d400090116000001160002478002,0x69406ad041a11000a8c0004d0000a,0x6a806ad02f7110007040004f1000a,0x694068c041a100b05f90004d5800a,0x6d906d8000306d40689068805f907040000011609a5010809ba000203,0x6d706da0a8c09ba000204,0x906da000009ba000205,0x6a8069406d606d5068c068b02f7041a01160108100b01161024010203,0x6ad06dd11001024010204,0x1dd06dd00001024010205]
private def page266 : Pages := .branch page264 page265
private def page267 : Pages := .branch page263 page266
private def page268 : Pages := .page #[0x5ca059705c205bc05920591116b12ea0be90dba1c91144a09bc000e2b,0x3b05d01e0009bc000e2c,0x5bb05d012eb09bc000e2d,0x5cd05cc05c905bd0595059409a70c9405f908662f6b21660f9e010e2b,0x5cb05d330ea0f9e010e2c,0x5c005d31ff10f9e010e2d,0x479002e02d2047804b901ab1d571e0012cb13740d910a3a0446001233,0x5c705d6094f0446001235,0x5d7002b05c701ab047904780d950f00094f0a3a1d5713740a8e009233,0x2e05d81e000a8e009234,0x2d205d812cb0a8e009235,0x59a003d05d2003b0598059719731e001ca71e001c5712ea0b1a00943b,0x4005db1e000b1a00943c,0x5ca05db116b0b1a00943d,0x5dd004005da002e059a002b1c851e001d591e0019730f000be800144b,0x5d705de0d950be800144d]
private def page269 : Pages := .branch page92 page268
private def page270 : Pages := .page #[0x3b703cf0fbb0fc0010a0d,0x3c503bf03d003a3039103ce21a1253a1f7b2278155908980ff401862b,0x39803d1057b0ff401862d,0x3a801ab13780a3a1db20002420032,0x3a80394137809410a360002478032,0x2d203a803ca024e0394039312cb13780bdd0d38094100f80946000c23,0x1ab03d50a3a0946000c24,0x1b03d500000946000c25,0x3d701ab001b03d602d2024e09450a3a000000f412cb0d380642008c23,0x3a803d813780642008c24,0x3d402d4026c03c702d702d60a3608910d380ae11c250d66104e010c23,0x3d303da1db2104e010c24,0x3c603da0bd9104e010c25,0x38f03cd02d203a8039601ab0bd50e7e12cb1378127f0a3a0940000a33,0x3d703dd09450940000a35,0x3d003a303dc03d3039802d41f7b22781c271db2057b08910fbc018a33]
private def page271 : Pages := .branch page269 page270
private def page272 : Pages := .branch page267 page271
private def page273 : Pages := .branch page261 page272
private def page274 : Pages := .branch page249 page273
private def page275 : Pages := .page #[0x427042f128b0994000e2d,0x42c042b0429041503ec03eb090b0dd8059508962e2722620ece010e2b,0x3e20431310e0ece010e2c,0x41704311f8b0ece010e2d,0x3f1002e02d203f003ee01ab1d551e0012cb13760d8b0a3a0446001233,0x420043409470446001235,0x3f5003d0430003b03f303ab19231e001c1f1e001aed130e0af600943b,0x4004361e000af600943c,0x42a043610270af600943d,0x438004003f1002e03f5002b1b1d1e001d551e0019230f000ba400144b,0x43504390d8d0ba400144d,0x303fb000001ba01ba0002630002,0x41100090158000001580002478002,0x40403fe04c80fc7057f0004d5800a,0x4040207800b121292000242000a,0x43d000400030411000a03fb057f078000000158095b01ba095c000203]
private def page276 : Pages := .branch page98 page275
private def page277 : Pages := .page #[0x628062f0d9b0bec00144d,0x305e50000015c015c0002630002,0x60000090148000001480002478002,0x604060902d7114407360004f1000a,0x5f105e904580ff705cf0004d5800a,0x63406330003060005e605e505cf0736000001480981015c0994000203,0x5ee06350ac80994000204,0x9063500000994000205,0x60405f10632063105e905e802d704580148015c0ff7016e0ffe010203,0x609063811440ffe010204,0x1dd063800000ffe010205,0x5f205fb12bb157a015e0004f10012,0xd05ef0000130313030002668012,0xd05f60000144414440002630012,0xd063b0634063305ef05ee0000015e05cf073613030ac8099400040b,0x5f6063e1444099400040c]
private def page278 : Pages := .branch page99 page277
private def page279 : Pages := .branch page276 page278
private def page280 : Pages := .page #[0x50e050304f7052c04fd04fc0295049c015201b00fdb02380fe2010203,0x513053011e00fe2010204,0x1dd053000000fe2010205,0x504050a1243160001de0004f10012,0xd05070000145a145a0002630012,0xd0533052d000400110501000001de059f078012b70b04095c00040b,0x5070535145a095c00040c,0x47050a053205130504050312b716000fe111e01243049c0fd001840b,0x5340537145a0fd001840c,0x50e053702950fd001840d,0x520001607141e002514000242001a,0x730520000d053305080507040f0714000001de1c5d145a09ae000613,0x16053b1e0009ae000614,0x11053b12b709ae000615,0x518008105390534050b050a15e119f01265145a21d516000f30010613,0x53a053e25140f30010614]
private def page281 : Pages := .branch page101 page280
private def page282 : Pages := .page #[0x24c032f093f093a000a35,0x32c031b02d70248031002d41f4122f41c251db4050f08910f88018a33,0x27503310a3a0f88018a35,0x31e003b13181e003118000242003a,0x316003b0fd91e000e26000263003a,0x31e031913181be508cd000247803a,0x319003b03260016031603151be51e001c2b1e000fd907600bd0008e1b,0x31e033613180bd0008e1c,0x730336040f0bd0008e1d,0x338031e032e0329031903180fdf13180bcf0ef21be5148c0988000e2b,0x3b03391e000988000e2c,0x330033912790988000e2d,0x33503340332032a031c031b08cd0e26054d08c42d6b22f40e76010e2b,0x333033c31180e76010e2c,0x32c033c1f410e76010e2d,0x321003d033b003b031f031e19111e001c011e001ac113180aee00943b]
private def page283 : Pages := .page #[0xd06e50000137313730002668012,0xd06ec0000143414340002630012,0xd072f0728072706e50726000000d0061306e613730a6c09d000040b,0x6ec0732143409d000040c,0x72b073209cf09d000040d,0x73006f1072e06fe06e806e7137314d6103d10dc133303fe105201840b,0x73107351434105201840c,0x6f90735030d105201840d,0x715001606e21e0024e2000242001a,0x6ef001605b31e00184c000263001a,0x6ef0715000d072f06ed06ec05b306e2000000d01d3f143409d2000613,0x16073a1e0009d2000614,0x734073a139f09d2000615,0x70307390737073106f206f11681184c135f1434235f14d6103a010613,0x738073d24e2103a010614,0x730073d1373103a010615]
private def page284 : Pages := .branch page282 page283
private def page285 : Pages := .branch page281 page284
private def page286 : Pages := .branch page279 page285
private def page287 : Pages := .page #[0x471003b048e001604ac046e1c2b1e001c4f1e00108707320bda008e1b,0x47b04b013020bda008e1c,0x4ac047b049d049704710470108713020bdb0e381c2b146609a0000e2b,0x3b04b21e0009a0000e2c,0x49604b2129d09a0000e2d,0x4af04ae04ab04980474047309290d7805b9088c2e8722180f14010e2b,0x4ad04b531020f14010e2c,0x49b04b51fa30f14010e2d,0x479002e02d20478047601ab1d571e0012cb13740d8f0a3a0446001233,0x4a404b8094b0446001235,0x47e003d04b4003b047c047b19411e001c3d1e001b5713020b0400943b,0x4004ba1e000b0400943c,0x4ac04ba10870b0400943d,0x4bc00400479002e047e002b1b8b1e001d571e0019410f000bbe00144b,0x4b904bd0d910bbe00144d,0x30483000001b401b40002630002]
private def page288 : Pages := .branch page105 page287
private def page289 : Pages := .page #[0xd06af00000bf0008a15,0x69f069606ae0676066006ab231124f2202321181643084c104201862b,0x66b06b1061d104201862d,0x67b01ab136a0a3a1da40002420032,0x67b0664136a095d0a0c0002478032,0x2d2067b06a50666066406a012cb136a0bf30d2c095d00be0964000c23,0x1b06b500000964000c25,0x6b601ab001b06a002d2066609630a3a000000be12cb0d2c0642008c23,0x67b06b7136a0642008c24,0x6b402d406a206a7066906680a0c08910d2c0c091c390d581052010c23,0x6b306b91da41052010c24,0x6a106b90bef1052010c25,0x6ae067606bb06b3066b02d4202321181c411da4061d08911040018a33,0x6b406bc0a0c1040018a35,0x677067e2fd712de1cf90002a8803a,0x677003b2fd71e0011d70002a1803a]
private def page290 : Pages := .branch page106 page289
private def page291 : Pages := .branch page288 page290
private def page292 : Pages := .page #[0x5af001605a805ae007305a41c951e0012df144a040f01a2047a008613,0xd05b00000047a008615,0x585008105ab05a505790578160b19f012a3144e21f715ce0f4e010613,0x5ac05b2250a0f4e010614,0x4705b212b70f4e010615,0x1b04a30009059f05430542000000ee000001860be101500be6008803,0x4a605b50d320be6008804,0x305b500000be6008805,0x5a30582057a04a8057d057c0ff111880be10d5e02bb0b790ffc018223,0x5aa05b804660ffc018224,0x4d305b80d320ffc018225,0x589058305f11fe312eb0004f4802a,0x589059405f121660dba0004f1002a,0x54e05910be3144a0866000263002a,0x58905bd05ba05aa0583058205f1086602c904661fe311881000010a0b,0x59405be21661000010a0c]
private def page293 : Pages := .branch page108 page292
private def page294 : Pages := .page #[0x3860009015e0000015e0002478002,0x37c037604f00fa9055d0004d5800a,0x4037a07800b1c129c000242000a,0x3b1000400030386000a0373055d07800000015e095b01d4095c000203,0x37a03b30b1c095c000204,0x389037c03b003af03760375024904f0015e01d40fa903060fbc010203,0x3b203b5129c0fbc010204,0x1dd03b500000fbc010205,0x37d038311c71662024c0004f10012,0xd03800000147214720002630012,0xd03b803b100040011037a0000024c055d078012b70b1c095c00040b,0x38003ba1472095c00040c,0x47038303b703b2037d037c12b716620fbb129c11c704f00f9801840b,0x3b903bc14720f9801840c,0x38903bc02490f9801840d,0x39d0016073a1e00253a000242001a]
private def page295 : Pages := .branch page293 page294
private def page296 : Pages := .branch page291 page295
private def page297 : Pages := .branch page286 page296
private def page298 : Pages := .page #[0x3b046f1e00099a000e2c,0x456046f1291099a000e2d,0x46c046b046804580433043209150da605a508942e5922400ef2010e2b,0x46a0472310a0ef2010e2c,0x45b04721f950ef2010e2d,0x3f1002e02d203f0043501ab1d551e0012cb13760d8d0a3a0446001233,0x463047509490446001235,0x476002b046301ab03f103f00d8f0f0009490a3a1d5513760a8c009233,0x2e04771e000a8c009234,0x2d2047712cb0a8c009235,0x43a003d0471003b0438043719311e001c2b1e001b1d130a0afe00943b,0x40047a1e000afe00943c,0x469047a10590afe00943d,0x47c00400479002e043a002b1b571e001d571e0019310f000bb200144b,0x476047d0d8f0bb200144d,0x30440000001b601b60002630002]
private def page299 : Pages := .branch page113 page298
private def page300 : Pages := .page #[0x62d066c12e21cd109ef000247803a,0x66c003b06480016066d06201cd11e001ce91e0011b306fa0bf0008e1b,0x62d067112e20bf0008e1c,0x66d062d065e0658066c062211b312e20bed0d941cd1143e09c6000e2b,0x3b06731e0009c6000e2c,0x670066f066b06590626062509ef0c4c061d08522fb321320fca010e2b,0x66e067530e20fca010e2c,0x65c0675200d0fca010e2d,0x62b002e02d2062a062801ab1d5d1e0012cb136e0d9b0a3a0446001233,0x6640678095d0446001235,0x679002b066401ab062b062a0da30f00095d0a3a1d5d136e0a96009233,0x2e067a1e000a96009234,0x2d2067a12cb0a96009235,0x630003d066c003b062e062d19871e001cd11e001cad12e20b2200943b,0x40067d1e000b2200943c,0x66d067d11b30b2200943d]
private def page301 : Pages := .branch page114 page300
private def page302 : Pages := .branch page299 page301
private def page303 : Pages := .page #[0x47053f056b054b0539053812b715e40fe911b21265048a0fde01840b,0x56d057014520fde01840c,0x546057002a90fde01840d,0x5580016070e1e00250e000242001a,0x730558000d056c053d053c040f070e000001be1c65145209b2000613,0x1605741e0009b2000614,0x11057412b709b2000615,0x55000810572056d0540053f15f719f01287145221e715e40f40010613,0x5730577250e0f40010614,0x47057712b70f40010615,0x543001b0be100000be10002668022,0x56b054b057a04a8054605450fe911b20be10d5e02a90b510fee018223,0x571057b04740fee018224,0x4d3057b0d320fee018225,0x552054c05e51fd112db0004f4802a,0x552055d05e521820dce0004f1002a]
private def page304 : Pages := .branch page116 page303
private def page305 : Pages := .page #[0x34902cd051a0f9b05410004d5800a,0x4034707800b3012b0000242000a,0x37000040003026e000a00500541078000000160095b01ec095c000203,0x34703720b30095c000204,0x27003490280005102cd02cc023f051a016001ec0f9b032c0faa010203,0x371037412b00faa010204,0x1dd037400000faa010205,0x34a035111b1167802620004f10012,0xd034e0000147814780002630012,0xd03770370000400110347000002620541078012b70b30095c00040b,0x34e03791478095c00040c,0x47035103760371034a034912b716780fa912b011b1051a0f8801840b,0x378037b14780f8801840c,0x270037b023f0f8801840d,0x3630016073e1e00253e000242001a,0x730363000d0377034f034e040f073e000002621c3f1478098e000613]
private def page306 : Pages := .page #[0x76e076f142e106601840c,0x746076f0329106601840d,0x745001b0c6b00000c6b0002c58022,0x772001b0c6b00000c6b0002668022,0x756001b0d1a00000d1a0002478022,0x76c074a0773075807460745105710a80c6b0d4203290c6b106c018223,0x770077503c8106c018224,0x77407750d1a106c018225,0x7770770075b0765076c0762035103c8067f075c105720b6107801022b,0x74a077810a8107801022c,0x74b07782075107801022d,0x77a074a30ed10a801000e]
private def page307 : Pages := .branch page305 page306
private def page308 : Pages := .branch page304 page307
private def page309 : Pages := .branch page302 page308
private def page310 : Pages := .page #[0x4e704ef30fc0f36010e2c,0x4de04ef1fb10f36010e2d,0x4be003d04ee003b04bc04bb194f1e001c571e001b8b12fc0b0a00943b,0x4004f21e000b0a00943c,0x4e604f210b70b0a00943d,0x4f400400479002e04be002b1bc11e001d571e00194f0f000bc800144b,0x4b904f50d910bc800144d,0x4d500090152000001520002478002,0x4c904c304ae0fd705950004d5800a,0x4f80004000304d5000a04830595078000000152095b01b4095c000203,0x4c704f90b0c095c000204,0x4d804c904f704bf04c304c2027f04ae015201b40fd702720fdc010203,0x4dd04fb12140fdc010204,0x1dd04fb00000fdc010205,0x4ca04d01223161a01fa0004f10012,0xd04cd0000146014600002630012]
private def page311 : Pages := .branch page120 page310
private def page312 : Pages := .page #[0x13702e80b71151609a4000263002a,0x2d902f0027002c202cf004e040909a4023f05401e6312c80f42010a0b,0x2cd02f10f9b0f42010a0d,0x25202e800110017013702c01227151612b714a40b71028a0bbc008a13,0xd02f300000bbc008a15,0x2f4002402d2022f025201ab0bbb0f0012cb137a12270a3a0928000a33,0x24c02f5093f0928000a35,0x2f202ef02d7024802d902d41edd24161c251db4040908910efa018a33,0x27502f70a3a0efa018a35,0x2eb003b13341e003134000242003a,0x2eb02e913341b1107dd000247803a,0x2e9003b00180016025800131b111e001c131e000f4f07800ba2008e1b,0x7302fb040f0ba2008e1d,0x2fc02eb02f4002402e902e80fb113340bbb0f001b1115160962000e2b,0x3b02fd1e000962000e2c,0x2f602fd12670962000e2d]
private def page313 : Pages := .page #[0x6b206ea06e806e2069f069e165f18981333143a231115081014010613,0x6e906f024ea1014010614,0x6e106f0134b1014010615,0x6a706ba0c090d5200a40004d00022,0x6a7001b0c0900000c090002c58022,0x6f4001b0c0900000c090002668022,0x6b8001b0d2800000d280002478022,0x6df06ad06f506ba06a806a7102311000c090d5202f70c091036018223,0x6e706f703fe1036018224,0x6f606f70d281036018225,0x6bd06ae06332023132b0004f4802a,0x6bd06c8063320fe0d640004f1002a,0x6b006c60bef14360846000263002a,0x6bd06fc06f906e706ae06ad06330846030d03fe202311001022010a0b,0x6c806fd20fe1022010a0c,0x6df06fd10231022010a0d]
private def page314 : Pages := .branch page312 page313
private def page315 : Pages := .branch page311 page314
private def page316 : Pages := .page #[0x5eb05b305e905bf05ab05aa12df15bc0ff7116612a304660ff201840b,0x5ec05f0144a0ff201840c,0x5ba05f002c90ff201840d,0x5cf001607021e002502000242001a,0x5b1001604791e001986000263001a,0x5b105cf000d05ea05af05ae047907020000018c1c95144a09bc000613,0x1605f51e0009bc000614,0x5ef05f5130309bc000615,0x5f7001605ef05f605b105ea1cbf1e00130314440479018c04d0008613,0xd05f8000004d0008615,0x5c405f405f205ec05b405b3161d198612bb144a220515bc0f88010613,0x5f305fa25020f88010614,0x5eb05fa12df0f88010615,0x5b904a80b950d5e00e40004d00022,0x5b7001b0be500000be50002668022,0x1b05fd000905e505b705b6000000e40000015c0be5014c0bea008803]
private def page317 : Pages := .branch page123 page316
private def page318 : Pages := .page #[0x2e03ef1e000a8a009234,0x2d203ef12cb0a8a009235,0x3ae003d03e9003b03ac03ab19191e001c191e001ad7130e0af200943b,0x3e103f20ffb0af200943d,0x3f3004003f1002e03ae002b1aed1e001d551e0019190f000b9800144b,0x3ee03f40d8b0b9800144d,0x303b4000001c001c00002630002,0x3c90009015a0000015a0002478002,0x3bd03b704da0fbb05710004d5800a,0x403bb07800b161296000242000a,0x3f80004000303c9000a03b4057107800000015a095b01c0095c000203,0x3bb03fa0b16095c000204,0x3cc03bd03f703f603b703b6025304da015a01c00fbb02e00fc8010203,0x3f903fc12960fc8010204,0x1dd03fc00000fc8010205,0x3be03c411e1165002360004f10012]
private def page319 : Pages := .branch page317 page318
private def page320 : Pages := .branch page315 page319
private def page321 : Pages := .branch page309 page320
private def page322 : Pages := .branch page297 page321
private def page323 : Pages := .branch page274 page322
private def page324 : Pages := .branch page226 page323
private def data2 : Reader 11 := page324.read (by decide)
private def assumptions2 : List (Fact 11) := [(.bound 6 (.pos .x) 1440),(.bound 6 (.pos .x) 1309),(.bound 6 (.neg .y) (-2406))]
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
private theorem part2_1296 : Segment initial assumptions2 data2 1296 1344 := segment_of_test 1296 48 (by decide +kernel)
private theorem part2_1344 : Segment initial assumptions2 data2 1344 1392 := segment_of_test 1344 48 (by decide +kernel)
private theorem part2_1392 : Segment initial assumptions2 data2 1392 1440 := segment_of_test 1392 48 (by decide +kernel)
private theorem part2_1440 : Segment initial assumptions2 data2 1440 1488 := segment_of_test 1440 48 (by decide +kernel)
private theorem part2_1488 : Segment initial assumptions2 data2 1488 1536 := segment_of_test 1488 48 (by decide +kernel)
private theorem part2_1536 : Segment initial assumptions2 data2 1536 1584 := segment_of_test 1536 48 (by decide +kernel)
private theorem part2_1584 : Segment initial assumptions2 data2 1584 1632 := segment_of_test 1584 48 (by decide +kernel)
private theorem part2_1632 : Segment initial assumptions2 data2 1632 1680 := segment_of_test 1632 48 (by decide +kernel)
private theorem part2_1680 : Segment initial assumptions2 data2 1680 1728 := segment_of_test 1680 48 (by decide +kernel)
private theorem part2_1728 : Segment initial assumptions2 data2 1728 1776 := segment_of_test 1728 48 (by decide +kernel)
private theorem part2_1776 : Segment initial assumptions2 data2 1776 1824 := segment_of_test 1776 48 (by decide +kernel)
private theorem part2_1824 : Segment initial assumptions2 data2 1824 1872 := segment_of_test 1824 48 (by decide +kernel)
private theorem part2_1872 : Segment initial assumptions2 data2 1872 1916 := segment_of_test 1872 44 (by decide +kernel)
private theorem leaf2 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 6) (.pos .x) 1440) (hl2 : Upper (p 6) (.pos .x) 1309) (hr3 : Upper (p 6) (.neg .y) (-2406)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=1915) hs hd ?_ (append_segment (append_segment (append_segment (append_segment (append_segment part2_0 part2_48) (append_segment part2_96 (append_segment part2_144 part2_192))) (append_segment (append_segment part2_240 part2_288) (append_segment part2_336 (append_segment part2_384 part2_432)))) (append_segment (append_segment (append_segment part2_480 part2_528) (append_segment part2_576 (append_segment part2_624 part2_672))) (append_segment (append_segment part2_720 part2_768) (append_segment part2_816 (append_segment part2_864 part2_912))))) (append_segment (append_segment (append_segment (append_segment part2_960 part2_1008) (append_segment part2_1056 (append_segment part2_1104 part2_1152))) (append_segment (append_segment part2_1200 part2_1248) (append_segment part2_1296 (append_segment part2_1344 part2_1392)))) (append_segment (append_segment (append_segment part2_1440 part2_1488) (append_segment part2_1536 (append_segment part2_1584 part2_1632))) (append_segment (append_segment part2_1680 part2_1728) (append_segment part2_1776 (append_segment part2_1824 part2_1872)))))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> assumption
private def page325 : Pages := .page #[0x3fa03ff12120f58010204,0x25103ff00000f58010205,0x3d403db124315b401b80004f10012,0xd03d90000149a149a0002630012,0xd040203f9022c025703d1000001b80533071a13530af809aa00040b,0x3d90404149a09aa00040c,0x28f03db040103fa03d403d3135315b40f571212124304ee0fb801840b,0x4030406149a0fb801840c,0x2870406028f0fb801840d,0x3e4030b169723131cd50004f4801a,0x3e4001616971e0007680002e1001a,0x40a001607681e002568000242001a,0x263040a000d0402040903d905770768000001b81cd5149a096e000613,0x16040c1e00096e000614,0x3e4029304080403030b03db169718881247149a231315b40fc2010613,0x40b040e25680fc2010614]
private def page326 : Pages := .branch page0 page325
private def page327 : Pages := .page #[0x3e003d01f7003b01d20041167f1e001b8f1e001ab114a4095c00943b,0x1fa020011b5095c00943d,0x1ed01d9071c0b041220000242000a,0x1dd01d504bb099f0e5b000266800a,0x1dd01d904bb0b040648000263000a,0x1ed01d5071c099f0283000247800a,0x1dd01ed000301e401d501d404bb071c000002f6099f01a809a8000203,0x1d902060b0409a8000204,0x90206000009a8000205,0x20801d90009020701dd01e409a70b040000015c04bb02f604bc008203,0x1ed0209071c04bc008204,0x1e10017023014a416d40002420012,0xd01da0000133f133f0002668012,0x1e101da0230133f110f0002478012,0xd01e101dd01ed01da01d90000023004bb071c133f0b0409a800040b,0x17020e14a409a800040c]
private def page328 : Pages := .branch page326 page327
private def page329 : Pages := .page #[0x2f902ff1213095c00943d,0x2df02dc04fa0f4d05290004d5800a,0x28702df02b102b002dc02db028f04fa024601500f4d02c60f54010203,0x286030212140f54010204,0x251030200000f54010205,0x2e002e2123915c401c40004f10012,0x28f02e20304028602e002df135315c40f531214123904fa0fb001840b,0x48030614a40fb001840c,0x2870306028f0fb001840d,0x2eb02930308004802e302e216311888123f14a4230f15c40fc0010613,0x1b9030925800fc0010614,0x28f030913530fc0010615,0x2ea02fb08a8229e15a20004d0002a,0x2f302fb0669229e0e1a0004f1002a,0x2e802f00bc313cd1f91000266802a,0x2f0030c0257001702e8030513cd15a2135314a40bc301c40bc6008a13]
private def page330 : Pages := .branch page5 page329
private def page331 : Pages := .branch page328 page330
private def page332 : Pages := .page #[0x3043c0000014601460002630002,0x43e00090230000002300002478002,0x447044104d20f5f05470004d5800a,0x45f044507120ae811fa000242000a,0x45f024c071209a90297000247800a,0x482045f0003043e024c043c054707120000023009a9014609b0000203,0x44504850ae809b0000204,0x90485000009b0000205,0x4870445000904860482043e09af0ae8000001380547023004fc008203,0x45f0488071204fc008204,0x48404470481048004410440029704d2023001460f5f02aa0f70010203,0x483048a11fa0f70010204,0x251048a00000f70010205,0x448044f124f159401a20004f10012,0xd044d0000148614860002630012,0xd048d0482045f02570445000001a20547071213530ae809b000040b]
private def page333 : Pages := .branch page9 page332
private def page334 : Pages := .page #[0x38002b01ab0052024101b3095b0f000a3b0b401bb512fe0b02009233,0x270028010b70b02009235,0x3e003d0279003b02430041167f1e001bbf1e001b3514a4095c00943b,0x27c028211ef095c00943d,0x3024b0000015201520002630002,0x24e0009024a0000024a0002478002,0x22c0256071a0afa1214000242000a,0x22c024c071a09a9028f000247800a,0x259022c0003024e024c024b04d3071a0000024a09a9015209aa000203,0x25602880afa09aa000204,0x24c0256000902890259024e09a90afa0000015004d3024a04d4008203,0x22c028a071a04d4008204,0x287025b0285028402520250028f0572024a01520ec303520f16010203,0x286028c12140f16010204,0x251028c00000f16010205,0xd02570000135313530002668012]
private def page335 : Pages := .branch page333 page334
private def page336 : Pages := .page #[0x375036b037d01bc036303621fa922861b511e3e069306b50f58018a33,0x37b0380089c0f58018a34,0x1bd038008c20f58018a35,0x369003b12311e000bce000263003a,0x41036714a41bf70753000247803a,0x36900410379037403670377123114a40bd70df81bf7158a0826000e2b,0x37f038513db0826000e2d,0x386003b037f0377036903741c011e0013db158a12310df80666008e2b,0x37903870bd70666008e2d,0x38403830382037b036c036b07530bce0695089c2fbd22861022010e2b,0x4d038932a41022010e2c,0x37503891fa91022010e2d,0x38800410372004003860370123d14a41b8d1e001c011be4025c000e53,0x3b038c1e00025c000e54,0x3e038d0386003b03720041167f1ba41c011e001b8d14a4095c00943b,0x388038e123d095c00943d]
private def page337 : Pages := .branch page12 page336
private def page338 : Pages := .branch page335 page337
private def page339 : Pages := .branch page331 page338
private def page340 : Pages := .page #[0x43a043f120a0f60010204,0x251043f00000f60010205,0x408040f124715a601ae0004f10012,0xd040d0000149214920002630012,0xd04420439022c02570405000001ae053b071a13530af009aa00040b,0x40d0444149209aa00040c,0x28f040f0441043a04080407135315a60f5f120a124704e20fc001840b,0x443044614920fc001840c,0x2870446028f0fc001840d,0x41b041016a523151cdd0004f4801a,0x41b001616a51e00075a0002e1001a,0x44a0016075a1e00255a000242001a,0x263044a000d04420449040d0577075a000001ae1cdd1492097a000613,0x16044c1e00097a000614,0x41b0293044804430410040f16a51888124f1492231515a60fc6010613,0x44b044e255a0fc6010614]
private def page341 : Pages := .branch page17 page340
private def page342 : Pages := .page #[0x38002b01ab005201ff01b3095b0f000a3b0b401b9f12fe0b02009233,0x22d024010b30b02009235,0x3e003d0239003b02010041167f1e001bad1e001b1114a4095c00943b,0x23c024211d9095c00943d,0x20a02070260015c03bc0002420002,0x302070000015c015c0002630002,0x20a00090260000002600002478002,0x22c020f071a0afc1216000242000a,0x212020804cf09a70e77000266800a,0x22c0208071a09a7028d000247800a,0x212022c0003020a0208020704cf071a0000026009a7015c09aa000203,0x20f024a0afc09aa000204,0x9024a000009aa000205,0x24c020f0009024b0212020a09a90afc0000015204cf026004d0008203,0x22c024d071a04d0008204,0x24902140246024502480244028d05f40260015c0e7703bc0ec4010203]
private def page343 : Pages := .branch page341 page342
private def page344 : Pages := .page #[0x338033f08a40f4e018a34,0x1bd033f08c20f4e018a35,0x323003b121b1e000be4000263003a,0x41032114a41be3073f000247803a,0x32300410336033303210332121b14a40bcb0e0a1be3159c081a000e2b,0x33e034413d3081a000e2d,0x345003b033e0332032303331bed1e0013d3159c121b0e0a065a008e2b,0x33603460bcb065a008e2d,0x34303420341033803260325073f0be4068b08a42fa122941018010e2b,0x4d034832a41018010e2c,0x33403481f971018010e2d,0x38002b01ab0052032801b3095b0f000a3b0b401c0f12fe0b02009233,0x33c034b11130b02009235,0x3e003d0345003b032a0041167f1e001bed1e001b7714a4095c00943b,0x347034d1225095c00943d,0x330032e04f20f5505310004d5800a]
private def page345 : Pages := .branch page20 page344
private def page346 : Pages := .branch page343 page345
private def page347 : Pages := .page #[0x479047f01ab005204760475095f0e240a3b0b401c4d12d20b56009233,0x2e04c01e000b56009234,0x4aa04c011330b56009235,0x4c2002e04bf0033047904781c891e0016b11e00095f05360982001243,0x47f04c30e240982001244,0x3704c300000982001245,0x4bd0041047d004004ba047b133514a41c0f1e001ccb19fa053c000e53,0x3b04c61e00053c000e54,0x3e04c704ba003b047d0041167f18c41ccb1e001c0f14a4095c00943b,0x4bd04c81335095c00943d,0x4c9004004c2002e003e047f1c911e001c891e00167f0e240be800144b,0x4c704ca18c40be800144c,0x493048c04b80f6f055b0004d5800a,0x4cc04af0003048904870486055b06ee0000021609af013809ca000203,0x49004cd0ad609ca000204,0x904cd000009ca000205]
private def page348 : Pages := .branch page24 page347
private def page349 : Pages := .page #[0x2a102bd02570017029b02b613c915b2135314a40bbd01e40bc2008a13,0xd02c000000bc2008a15,0x2bc01b902bf02ac029e029d230b25801f8722b415ff08b00fde01862b,0x29302c218880fde01862c,0x2a402c206470fde01862d,0x1ab0052024c02560270022c0a3b0b4009a90afa10b7071a0be4008c0b,0x2b202c504f70be4008c0d,0x2c102be02c601b302a100520bc10e3610db12fe13c90b400990000a33,0x1ab02c70a3b0990000a35,0x2bf02ac029f01bc02a402a31f8722b41af31e3e064706590f14018a33,0x2c302c908aa0f14018a34,0x1bd02c908c20f14018a35,0x2aa003b12071e000bf8000263003a,0x4102a814a41bd3072f000247803a,0x2aa004102c102be02a802bd120714a40bc10e361bd315b2080e000e2b,0x2c802ce13cb080e000e2d]
private def page350 : Pages := .branch page348 page349
private def page351 : Pages := .page #[0x18201b3017b001d01ab01960ff712fe0bd10f000a3b020a099c000c23,0x5201c00b40099c000c24,0x1ab0052001b01c10182001d0a3b0b40000001a40ff70f000426008c23,0x1b301c212fe0426008c24,0x1370024018201b301ad00520b710f000ff712fe131d0b400952000a33,0x1ab01c40a3b0952000a35,0x1b101af107b1acf2b4b000266803a,0x1b1003b107b1e000d84000263003a,0x4101af14a41acf062b000247803a,0x1b100410137002401af0144107b14a40b710f001acf164e07b2000e2b,0x1c501c9138d07b2000e2d,0x1ca003b01c5014401b100241b3f1e00138d164e107b0f0005e4008e2b,0x4101cb14a405e4008e2c,0x13701cb0b7105e4008e2d,0x1c801c701b801bb01c60150062b0d84041d0a782b4b254e0e1c010e2b,0x4d01ce32a40e1c010e2c]
private def page352 : Pages := .page #[0x1bd03be08c20f5c018a35,0x3a4003b124d1e000bb2000263003a,0x4103a214a41c0d0769000247803a,0x3a4004103b803b303a203b6124d14a40be70df21c0d15840838000e2b,0x3bd03c313e70838000e2d,0x3c4003b03bd03b603a403b31c1f1e0013e71584124d0df2067a008e2b,0x3b803c50be7067a008e2d,0x3c203c103c003ba03a703a607690bb2069908942fd9227e102c010e2b,0x4d03c732a4102c010e2c,0x3b403c71fbf102c010e2d,0x3c6004103ab004003c403a9126114a41ba91e001c1f1b5a02f8000e53,0x3b03ca1e0002f8000e54,0x3e03cb03c4003b03ab0041167f1b081c1f1e001ba914a4095c00943b,0x3c603cc1261095c00943d,0x33103b2124115bc01bc0004f10012,0xd03b0000014a214a20002630012]
private def page353 : Pages := .branch page351 page352
private def page354 : Pages := .branch page350 page353
private def page355 : Pages := .branch page346 page354
private def page356 : Pages := .branch page339 page355
private def page357 : Pages := .page #[0x41303f1037d01bc03e903e81fe122701b511e3e069d06d50f64018a33,0x41a042008800f64018a34,0x1bd042008c20f64018a35,0x3ef003b12771e000b88000263003a,0x4103ed14a41c31078d000247803a,0x3ef00410418041203ed0415127714a40bfd0de81c31157a084e000e2b,0x41f042513f7084e000e2d,0x426003b041f041503ef04121c451e0013f7157a12770de80692008e2b,0x41804270bfd0692008e2d,0x42404230422041a03f203f1078d0b8806a1088030032270103c010e2b,0x4d042932a4103c010e2c,0x41304291fe1103c010e2d,0x3803f801ab0052036e01b3095b0eea0a3b0b401c1712fe0b0a009233,0x2e042c1e000b0a009234,0x41d042c11170b0a009235,0x42e002e00340033003800361c211e00167f1e00095b05a4095c001243]
private def page358 : Pages := .branch page33 page357
private def page359 : Pages := .page #[0x20c021e133f0f36010615,0x1b01f00009020701e5020a000001980000015c0be102600be4008803,0x3022100000be4008805,0x1e901f20b9913ad1f47000266802a,0x1f901f20e8813ad0525000247802a,0x1f201f60210001701e9021c13ad161e134f14a40b9902100baa008a13,0xd022500000baa008a15,0x22001b9022301fc021801eb227525801f47239e151b0a480fc601862b,0x217022718b00fc601862c,0x1ee01ab109d0a3b1ad90002668032,0x1ee0052109d0b40055d0002630032,0x1ab00520208020f01ee01ed0a3b0b4009a70afc109d071c0be4008c0b,0x1b3022b12fe0be4008c0c,0x212022b04cf0be4008c0d,0x22d01b3022201c301ab01f010b312fe0be30ed80a3b019809aa000c23,0x52022e0b4009aa000c24]
private def page360 : Pages := .branch page358 page359
private def page361 : Pages := .page #[0x2f900410312030d02f7030c121314a40bc70e1a1bdd15a20814000e2b,0x31a032013cf0814000e2d,0x321003b031a030c02f9030d1be31e0013cf15a212130e1a0654008e2b,0x31203220bc70654008e2d,0x31f031e031d031402fc02fb07390bec067f08a62f93229e1010010e2b,0x4d032432a41010010e2c,0x30e03241f911010010e2d,0x38002b01ab005202fe01b3095b0f000a3b0b401c0112fe0b02009233,0x3180327110d0b02009235,0x3e003d0321003b03000041167f1e001be31e001b6f14a4095c00943b,0x3230329121b095c00943d,0x307030404f40f53052f0004d5800a,0x287030702b102b003040303028f04f4024601500f5302c00f56010203,0x286032c12140f56010204,0x251032c00000f56010205,0x28f030a032e028603080307135315c00f551214123f04f40fb201840b]
private def page362 : Pages := .branch page36 page361
private def page363 : Pages := .branch page360 page362
private def page364 : Pages := .page #[0x468047006b1225c0dd40004f1002a,0x45604650c0914072011000266802a,0x49b0496045604a00495049f058f074a0c090dd41ce7156808b000062b,0x1604a21e0008b000062c,0x46504a30495001604560496140715501ce71e000c09074a06aa008a1b,0x4a004a40dd406aa008a1c,0x49b04a4058f06aa008a1d,0x49e049704a10470045904582321254a2011225c16b50874102201862b,0x29304a71888102201862c,0x46804a706b1102201862d,0x46701ab06f70a3b11330002c58032,0x475005212d20b401e120002420032,0x4aa01ab11330a3b1b6f0002668032,0x47501ab12d20a3b08960002478032,0x1ab00520487049004aa045f0a3b0b4009af0ad6113307120be4008c0b,0x47504ae12d20be4008c0c]
private def page365 : Pages := .branch page40 page364
private def page366 : Pages := .page #[0x29b0298027001b3027200520bbd0e5010b712fe13c10b40098e000a33,0x1ab02a00a3b098e000a35,0x299027e029f01bc027502741f7522c81af31e3e062706290f0a018a33,0x29d02a208b00f0a018a34,0x1bd02a208c20f0a018a35,0x27c003b11ef1e000c10000263003a,0x41027914a41bbf071b000247803a,0x27c0041029b02980279029711ef14a40bbd0e501bbf15c4080a000e2b,0x2a102a713c9080a000e2d,0x2a8003b02a10297027c02981bd31e0013c915c411ef0e50064a008e2b,0x29b02a90bbd064a008e2d,0x2a602a502a4029d027f027e071b0c10064708b02f3f22c80ff0010e2b,0x4d02ab32a40ff0010e2c,0x29902ab1f750ff0010e2d,0x3e003d02a8003b02830041167f1e001bd31e001b4b14a4095c00943b,0x2aa02ae1207095c00943d]
private def page367 : Pages := .branch page365 page366
private def page368 : Pages := .page #[0x19b019a01940152018c015005210eb803130adc29d1254e0c52010e2b,0x19301a01d850c52010e2d,0x3e003d019f003b01910041167f1e0019c91e0018a314a4095c00943b,0x19d01a20f49095c00943d,0x13701990b7112171d89000266802a,0x2401990f0012170317000247802a,0x18e0197138009350a4a0002478032,0x19d003b0f491e000eb6000263003a,0x41019f14a419c90525000247803a,0x1a801a701a5015201a1015005250eb603170adc29d7254e0c58010e2b,0x1a401a91d890c58010e2d,0xa3b008031,0x13700240182018e019900520b710f000ff7138012170b4008e2000a33,0x1ab01ac0a3b08e2000a35,0x19d004101370024019f01440f4914a40b710f0019c9164e07b2000e2b,0x1ad01ae131d07b2000e2d]
private def page369 : Pages := .page #[0x41038614a41c01075d000247803a,0x38800410396039103860394123d14a40bdd0df61c011588082c000e2b,0x39b03a113e1082c000e2d,0x3a2003b039b0394038803911c0d1e0013e11588123d0df60670008e2b,0x39603a30bdd0670008e2d,0x3a0039f039e0398038b038a075d0bc20697089a2fcb22821026010e2b,0x4d03a532a41026010e2c,0x39203a51fb31026010e2d,0x3a40041038f004003a2038d124d14a41b991e001c0d1ba402a6000e53,0x3b03a81e0002a6000e54,0x3e03a903a2003b038f0041167f1b5a1c0d1e001b9914a4095c00943b,0x3a403aa124d095c00943d,0x399030b168323131ccb0004f4801a,0x399001616831e00077c0002e1001a,0x3ad0016077c1e00257c000242001a,0x26303ad000d035003ac00170577077c000001be1ccb14a4095e000613]
private def page370 : Pages := .branch page368 page369
private def page371 : Pages := .branch page367 page370
private def page372 : Pages := .branch page363 page371
private def page373 : Pages := .page #[0x45a042d022201c301ab022f111f12f60be30ed80a3b019609b0000c23,0x5204600b4009b0000c24,0x1ab0052001b0461045a01c30a3b0b4000000190111f0ed80426008c23,0x42d046212f60426008c24,0x4560452045a042d041f00520c090de2111f12f613f70b4009cc000a33,0x1ab04640a3b09cc000a35,0x453042a045c045b042204211ff522681b5b1e3606a106e30f6c018a33,0x458046608740f6c018a34,0x45d046608ba0f6c018a35,0x428003b128f1e000b70000263003a,0x41042614a41c4507a1000247803a,0x42800410456045204260451128f14a40c090de21c451574085a000e2b,0x465046b1407085a000e2d,0x46c003b04650451042804521c611e0014071574128f0de206aa008e2b,0x456046d0c0906aa008e2d,0x46a046904680458042b042a07a10b7006b10874301d22681048010e2b]
private def page374 : Pages := .branch page48 page373
private def page375 : Pages := .page #[0x257025f1353095c000615,0x260001602570017021d021c1caf1e00135314a4056f02100578008613,0x13026107800578008614,0xd026100000578008615,0x25e025d025c00480220021f152b189011bf14a42275164a0f86010613,0x1b9026425800f86010614,0x2530264134f0f86010615,0x228023e08ea230015f40004d0002a,0x22602310ba913b91f63000266802a,0x2310267025700170226026213b915f4135314a40ba902080bb4008a13,0xd026900000bb4008a15,0x26601b90268023e025e022822d525801f632300152b08ea0fd001862b,0x25d026b18900fd001862c,0x234026b05bf0fd001862d,0x22d01ab10b30a3b1aef0002668032,0x1ab0052024c0256022d022c0a3b0b4009a90afa10b3071a0be4008c0b]
private def page376 : Pages := .branch page374 page375
private def page377 : Pages := .page #[0x1ab035f0a3b099c000a35,0x3540349035c01bc034103401f9f228c1b4f1e3e068b06a90f56018a33,0x35a036108a00f56018a34,0x1bd036108c20f56018a35,0x347003b12251e000bda000263003a,0x41034514a41bed0749000247803a,0x34700410358035303450356122514a40bd10e001bed15920820000e2b,0x360036613d70820000e2d,0x367003b03600356034703531bf71e0013d7159212250e000660008e2b,0x35803680bd10660008e2d,0x36503640363035a034a034907490bda069308a02faf228c101e010e2b,0x4d036a32a4101e010e2c,0x354036a1f9f101e010e2d,0x38002b01ab0052034c01b3095b0f000a3b0b401c1512fe0b02009233,0x35e036d11150b02009235,0x3690041034e00400367003d123114a41b811e001bf71e00021c000e53]
private def page378 : Pages := .branch page51 page377
private def page379 : Pages := .branch page376 page378
private def page380 : Pages := .page #[0x4b504de143f092c00062d,0x4b504df04e0001604a604a5143f14d41d6b1e000c39072a06fc008a1b,0x4bc04e10da806fc008a1c,0x4dd04e105ed06fc008a1d,0x4b701ab07130a3b114f0002c58032,0x1ab005204cf04d204e404af0a3b0b4009c90ab0114f06ee0be8008c0b,0x4c104e512aa0be8008c0c,0x4d604e5056f0be8008c0d,0x4e304bc04e704c104b500520ce90da8115712aa143f0b400a86000a33,0x4df04e814d40a86000a34,0x1ab04e80a3b0a86000a35,0x1ab04e904ea04df04e704bc0a3b0a4e14c114d411570da8059e008c2b,0x4c104eb12aa059e008c2c,0x4e304eb0ce9059e008c2d,0x4ed04c104c2002e01ab04cb128712aa1c891e000a3b0cdc0380000c4b,0x4e904ee0a4e0380000c4c]
private def page381 : Pages := .branch page55 page380
private def page382 : Pages := .page #[0x28702de028f0faa01840d,0x2c4029302e0004802bc02bb16251888123914a4230b15c80fbc010613,0x1b902e125800fbc010614,0x28f02e113530fbc010615,0x2c302d308aa22a815a80004d0002a,0x2cb02d3065122a80e2a0004f1002a,0x2c102c80bc113cb1f8d000266802a,0x2c802e40257001702c102dd13cb15a8135314a40bc101cc0bc4008a13,0xd02e700000bc4008a15,0x2e301b902e602d302c402c3230f25801f8d22a8162508aa0fe001862b,0x29302e918880fe001862c,0x2cb02e906510fe001862d,0x2c601ab10db0a3b1b170002668032,0x1ab0052024c025602c6022c0a3b0b4009a90afa10db071a0be4008c0b,0x2d902ed051b0be4008c0d,0x2e802e502ee01b302c800520bc30e2a10ff12fe13cb0b400992000a33]
private def page383 : Pages := .branch page381 page382
private def page384 : Pages := .page #[0x1df001601da0017007301dc1c9b1e00133f14a4040f026a0550008613,0x1301e007800550008614,0xd01e000000550008615,0x1b01c1000901d4017b01d7000001a4000001a80bd103160be2008803,0x1c301e30ed80be2008804,0x301e300000be2008805,0x13701c50b71138d1eff000266802a,0x1cc01c50ec0138d04cd000247802a,0x1c5014401da0017013701e1138d164e133f14a40b7102300b9a008a13,0xd01e800000b9a008a15,0x8001b901e601cf004c01bb202325801eff248814930a780fa801862b,0x8101ea19f00fa801862c,0x1ab005201d501d9018201bf0a3b0b40099f0b040ff707260be2008c0b,0x1b301ec12fe0be2008c0c,0x1dd01ec04bb0be2008c0d,0x1ee01b301e501c301ab01c1109d12fe0be10ed80a3b01a409a8000c23]
private def page385 : Pages := .page #[0x3bd03df03d5001603b803d613e715801ccf1e000be70774067a008a1b,0x26303e00577067a008a1d,0x30b03d703dd03c803bb03ba231325741fcf2278168b08940ffe01862b,0x29303e218880ffe01862c,0x3c003e206990ffe01862d,0x3e103dc035e01b303bd00520bf10dee111512fe13e70b4009b4000a33,0x1ab03e50a3b09b4000a35,0x3dd03c8037d01bc03c003bf1fcf22781b511e3e069906c70f60018a33,0x3e303e7088a0f60018a34,0x1bd03e708c20f60018a35,0x3c6003b12611e000b9e000263003a,0x4103c414a41c1f077b000247803a,0x3c6004103e103dc03c403df126114a40bf10dee1c1f15800842000e2b,0x3e603ec13ef0842000e2d,0x3ed003b03e603df03c603dc1c311e0013ef158012610dee0686008e2b,0x3e103ee0bf10686008e2d]
private def page386 : Pages := .branch page384 page385
private def page387 : Pages := .branch page383 page386
private def page388 : Pages := .branch page379 page387
private def page389 : Pages := .branch page372 page388
private def page390 : Pages := .branch page356 page389
private def page391 : Pages := .page #[0x28f040e13530fc2010615,0x3e303f1088a2270157c0004d0002a,0x3e903f1069d22700de80004f1002a,0x3e103e60bf113ef1fe1000266802a,0x263040a03e1041204090411057707680bf10de81cd5157c088600062b,0x1604141e00088600062c,0x3e604150409001603e1040a13ef157a1cd51e000bf107680686008a1b,0x41204160de80686008a1c,0x263041605770686008a1d,0x410040b041303f103e403e3231525681fe122701697088a100801862b,0x29304191888100801862c,0x3e90419069d100801862d,0x1ab0052024c0405035e022c0a3b0b4009a90af01115071a0be4008c0b,0x3f9041c05330be4008c0d,0x4180412041d01b303e600520bfd0de8111712fe13ef0b4009bc000a33,0x1ab041e0a3b09bc000a35]
private def page392 : Pages := .branch page65 page391
private def page393 : Pages := .page #[0x208020e09a709a800040d,0x208020f0210001701dd01e109a70afc134f14a404bb023004d0008213,0xd0211000004d0008215,0x20c020b02030202020d0204133f16d40e5b1220110f06480eb001840b,0x48021314a40eb001840c,0x205021302830eb001840d,0x1e201df054f1c9b21eb000266801a,0x1e20016054f1e0018b0000263001a,0x1301df07801c9b151b000247801a,0x1e20013000d01e101df0017054f0780000002301c9b14a4095c000613,0x2100219134f095c000615,0x21a00160210001701e201e11cab1e00134f14a4054f02300570008613,0x13021b07800570008614,0xd021b00000570008615,0x2180217021500480216020b151b18b0113314a421eb16d40f36010613,0x1b9021e25800f36010614]
private def page394 : Pages := .branch page392 page393
private def page395 : Pages := .page #[0xd030f00000bc6008a15,0x2f0030c026000160310001313cd15a21caf1e000bc507800650008a1b,0x263031105770650008a1d,0x30b01b9030e02fb02eb02ea231325801f91229e163108a80fe201862b,0x293031318880fe201862c,0x2f3031306690fe201862d,0x2ee01ab10ff0a3b1b3b0002668032,0x1ab0052024c025602ee022c0a3b0b4009a90afa10ff071a0be4008c0b,0x301031705290be4008c0d,0x312030d031801b302f000520bc70e1a110d12fe13cd0b400994000a33,0x1ab03190a3b0994000a35,0x30e02fb031601bc02f302f21f91229e1b3b1e3e066906830f42018a33,0x314031b08a60f42018a34,0x1bd031b08c20f42018a35,0x2f9003b12131e000bec000263003a,0x4102f714a41bdd0739000247803a]
private def page396 : Pages := .branch page70 page395
private def page397 : Pages := .branch page394 page396
private def page398 : Pages := .page #[0x44d048f148609b000040c,0x487048f09af09b000040d,0x28f044f048c048304480447135315940f6f11fa124f04d20fce01840b,0x48e049214860fce01840c,0x484049202970fce01840d,0x459045016b523191ce70004f4801a,0x459001616b51e00074a0002e1001a,0x4960016074a1e00254a000242001a,0x2630496000d048d0495044d0577074a000001a21ce714860986000613,0x1604981e000986000614,0x4950016049104990263048d1ce71e00135f147a057701a20590008613,0xd049a00000590008615,0x45902930494048e0450044f16b5188812651486231915940fce010613,0x497049c254a0fce010614,0x28f049c13530fce010615,0x45804700874225c15680004d0002a]
private def page399 : Pages := .branch page74 page398
private def page400 : Pages := .page #[0x28f0265028e0286025c025b135315fa0f15121411bf05720f7e01840b,0x48029014a40f7e01840c,0x2870290028f0f7e01840d,0x263001605771e001888000263001a,0x26d02930292004802660265158f1888120d14a422d515fa0faa010613,0x1b9029425800faa010614,0x28f029413530faa010615,0x26c027e08c022c815c40004d0002a,0x275027e062722c80e500004f1002a,0x26a02720bb313c11f75000266802a,0x272029702570017026a026213c115c4135314a40bb302080bbe008a13,0xd029a00000bbe008a15,0x29601b90299027e026d026c22fd25801f7522c8158f08c00fd801862b,0x293029c18880fd801862c,0x275029c06270fd801862d,0x27001ab10b70a3b1af30002668032]
private def page401 : Pages := .branch page399 page400
private def page402 : Pages := .page #[0x37c030b167f23131cc90004f4801a,0x382038a069522820df60004f1002a,0x379037f0bd713db1fb3000266802a,0x26300130379039103900377057707800bd70df61cc9158a087800062b,0x1603931e00087800062c,0x37f0394039000160379001313db15881cc91e000bd707800666008a1b,0x263039505770666008a1d,0x30b01b90392038a037c037b231325801fb32282167f089c0fee01862b,0x293039718880fee01862c,0x382039706950fee01862d,0x3960391035e01b3037f00520bdd0df6111512fe13db0b4009a6000a33,0x1ab039a0a3b09a6000a35,0x392038a037d01bc038203811fb322821b511e3e069506bb0f5a018a33,0x398039c089a0f5a018a34,0x1bd039c08c20f5a018a35,0x388003b123d1e000bc2000263003a]
private def page403 : Pages := .branch page77 page402
private def page404 : Pages := .branch page401 page403
private def page405 : Pages := .branch page397 page404
private def page406 : Pages := .page #[0x28f044e13530fc6010615,0x41a042a0880226815740004d0002a,0x422042a06a122680de20004f1002a,0x418041f0bfd13f71ff5000266802a,0x41f0451044900160418044a13f715741cdd1e000bfd075a0692008a1b,0x45204540de20692008a1c,0x263045405770692008a1d,0x450044b0453042a041b041a2319255a1ff5226816a50880101401862b,0x29304571888101401862c,0x422045706a1101401862d,0x42101ab06e30a3b111f0002c58032,0x42d005212f60b401e360002420032,0x45a01ab111f0a3b1b5b0002668032,0x42d01ab12f60a3b08ba0002478032,0x1ab0052024c0445045a022c0a3b0b4009a90ae8111f071a0be4008c0b,0x42d045e12f60be4008c0c]
private def page407 : Pages := .branch page82 page406
private def page408 : Pages := .page #[0x247024f12160ec4010204,0x28000,0x251024f00000ec4010205,0xd02100000134f134f0002668012,0x21c02100210134f113f0002478012,0xd021c0212022c0210020f0000021004cf071a134f0afc09aa00040b,0x17025514a409aa00040c,0x24c025509a909aa00040d,0x24c0256025700170212021c09a90afa135314a404cf021004d4008213,0xd0258000004d4008215,0x253021f0252024702540214134f164a0ec31216113f05f40f3201840b,0x48025a14a40f3201840c,0x249025a028d0f3201840d,0x21d0016056f1e001890000263001a,0x13021a07801cab152b000247801a,0x21d0013000d021c021a0017056f0780000002101cab14a4095c000613]
private def page409 : Pages := .branch page407 page408
private def page410 : Pages := .page #[0x331030a124115c001be0004f10012,0x339030b166323131cbb0004f4801a,0x338034908a4228c15980004d0002a,0x3410349068b228c0e000004f1002a,0x336033e0bcb13d31f9f000266802a,0x26300130336035303510352057707800bcb0e001cbb1598086e00062b,0x1603551e00086e00062c,0x33e0356035100160336001313d315921cbb1e000bcb0780065a008a1b,0x26303570577065a008a1d,0x30b01b90354034903390338231325801f9f228c166308a40fe801862b,0x293035918880fe801862c,0x3410359068b0fe801862d,0x33c01ab11130a3b1b4f0002668032,0x1ab0052024c0256033c022c0a3b0b4009a90afa1113071a0be4008c0b,0x34f035d05310be4008c0d,0x3580353035e01b3033e00520bd10e00111512fe13d30b40099c000a33]
private def page411 : Pages := .branch page85 page410
private def page412 : Pages := .branch page409 page411
private def page413 : Pages := .page #[0x494049d1265157c018a0004f10012,0xd04d004cc04af049104900000018a055b06ee135f0ad609ca00040b,0x49904d1147a09ca00040c,0x4cf04d109c909ca00040d,0x4cf04d204d3049904cc04d009c90ab01393147a055b018a0570008213,0x4af04d406ee0570008214,0xd04d400000570008215,0x4a9049e16d323211cfb0004f4801a,0x49b04a5000d04d504d70499058f072a0000017e1cfb147a099e000613,0x1604d81e00099e000614,0x4d304d81393099e000615,0x4da001604d304d9049b04d51d311e0013931462058f017e05ee008613,0x4a504db072a05ee008614,0xd04db000005ee008615,0x4dd04a504a604bc04da04a305ed072a0c390da81d311550092c00062b,0x1604de1e00092c00062c]
private def page414 : Pages := .branch page89 page413
private def page415 : Pages := .page #[0x2cf003b02c802bd02aa02be1bd91e0013cb15b212070e36064c008e2b,0x2c102d00bc1064c008e2d,0x2cd02cc02cb02c302ad02ac072f0bf8065108aa2f6522b40ffc010e2b,0x4d02d232a40ffc010e2c,0x2bf02d21f870ffc010e2d,0x38002b01ab0052028101b3095b0f000a3b0b401bb912fe0b02009233,0x2c602d510db0b02009235,0x3e003d02cf003b02af0041167f1e001bd91e001b6314a4095c00943b,0x2d102d7120d095c00943d,0x2b802b505060f3d051b0004d5800a,0x28702b802b102b002b502b4028f0506024601500f3d02d60f4e010203,0x28602da12140f4e010204,0x25102da00000f4e010205,0x2b902bb122d15c801cc0004f10012,0x28f02bb02dc028602b902b8135315c80f4d1214122d05060faa01840b,0x4802de14a40faa01840c]
private def page416 : Pages := .branch page414 page415
private def page417 : Pages := .page #[0x1b701ce1e8f0e1c010e2d,0x3e003d01ca003b01b60041167f1e001b3f1e0019d714a4095c00943b,0x1cd01d11155095c00943d,0x6f01bf0003017a000a0050040f07260000032e095b01ec09a0000203,0x4a01d30b4809a0000204,0x901d3000009a0000205,0x1d5004a000901d4006f017a099f0b48000001a8040f032e0410008203,0x1bf01d607260410008204,0xd0071006f01bf0011004a00000370040f072612b70b4809a000040b,0x1701d814a409a000040c,0x1d501d8099f09a000040d,0x1d501d901da0017006f0071099f0b04133f14a4040f037004bc008213,0x1bf01db072604bc008214,0xd01db000004bc008215,0x730013000d01dc00180017040f07800000026a1c1314a4095c000613,0x1da01de133f095c000615]
private def page418 : Pages := .page #[0xd03ce034f022c02570256000001bc0531071a13530afa09aa00040b,0x3b003d014a209aa00040c,0x28f03b2032e028603310330135315bc0f551214124104f20fb401840b,0x3cf03d214a20fb401840c,0x28703d2028f0fb401840d,0x3bb030b168b23131ccf0004f4801a,0x3bb0016168b1e0007740002e1001a,0x3d6001607741e002574000242001a,0x26303d6000d03ce03d503b005770774000001bc1ccf14a20966000613,0x1603d81e000966000614,0x3bb029303d403cf030b03b2168b1888124314a2231315bc0fc0010613,0x3d703da25740fc0010614,0x3c003c8069922780dee0004f1002a,0x3b803bd0be713e71fcf000266802a,0x26303d603b803dc03d503b6057707740be70dee1ccf1584088000062b,0x1603de1e00088000062c]
private def page419 : Pages := .branch page417 page418
private def page420 : Pages := .branch page416 page419
private def page421 : Pages := .branch page412 page420
private def page422 : Pages := .branch page405 page421
private def page423 : Pages := .page #[0x3f8042f0eea095c001244,0x428004103f60040042603f4128f14a41bd31e001c451ab6039a000e53,0x3b04311e00039a000e54,0x3e04320426003b03f60041167f1a661c451e001bd314a4095c00943b,0x4280433128f095c00943d,0x4340040042e002e003e03f81beb1e001c211e00167f0eea0bd000144b,0x43204351a660bd000144c,0x303fc0000014e014e0002630002,0x3fe00090242000002420002478002,0x407040104e20f57053b0004d5800a,0x22c0405071a0af0120a000242000a,0x439022c000303fe024c03fc053b071a0000024209a9014e09aa000203,0x405043b0af009aa000204,0x24c04050009043c043903fe09a90af000000146053b024204ea008203,0x22c043d071a04ea008204,0x28704070438043704010400028f04e20242014e0f5702ba0f60010203]
private def page424 : Pages := .branch page98 page423
private def page425 : Pages := .page #[0x22601f9022d01b301f200520ba90e8810b312fe13ad0b40097e000a33,0x1ab02300a3b097e000a35,0x22301fc022901bc0224022a1f47239e1ad91e3e0525055d0e82018a33,0x228023208ea0e82018a34,0x1bd023208c20e82018a35,0x1fa003b11b51e000c4a000263003a,0x4101f714a41b8f06eb000247803a,0x1fa0041022601f901f701f611b514a40ba90e881b8f161e07f4000e2b,0x3b02371e0007f4000e2c,0x231023713b907f4000e2d,0x239003b0231023801fa01f91bad1e0013b9160c11b50e880630008e2b,0x41023a14a40630008e2c,0x226023a0ba90630008e2d,0x23602350234022801fd01fc06eb0c4a05bf08ea2e05239e0fa4010e2b,0x4d023d32a40fa4010e2c,0x223023d1f470fa4010e2d]
private def page426 : Pages := .branch page424 page425
private def page427 : Pages := .page #[0x48032f14a40fb201840c,0x287032f028f0fb201840d,0x314032508a62294159c0004d0002a,0x31d0325067f22940e0a0004f1002a,0x312031a0bc713cf1f97000266802a,0x31a0332026000160312001313cf159c1caf1e000bc707800654008a1b,0x263033505770654008a1d,0x30b01b90334032503150314231325801f972294164b08a60fe401862b,0x293033718880fe401862c,0x31d0337067f0fe401862d,0x31801ab110d0a3b1b490002668032,0x1ab0052024c02560318022c0a3b0b4009a90afa110d071a0be4008c0b,0x32b033b052f0be4008c0d,0x3360333033c01b3031a00520bcb0e0a111312fe13cf0b400998000a33,0x1ab033d0a3b0998000a35,0x3340325033a01bc031d031c1f9722941b491e3e067f069b0f4e018a33]
private def page428 : Pages := .branch page101 page427
private def page429 : Pages := .branch page426 page428
private def page430 : Pages := .page #[0x4aa04750222046301ab0461113312d20be30ed00a3b019009ca000c23,0x5204b00b4009ca000c24,0x1ab0052001b04b104aa04630a3b0b400000017611330ed00426008c23,0x47504b212d20426008c24,0x4a604a004aa0475046500520c390dd4113312d214070b400a04000a33,0x1ab04b40a3b0a04000a35,0x4a1047004ac04ab046804672011225c1b6f1e1206b106f70f7a018a33,0x4a804b608660f7a018a34,0x4ad04b608960f7a018a35,0x46e004104a604a0046c04a312b314a40c390dd41c611550088c000e2b,0x4b504b9143f088c000e2d,0x4ba003b04b504a3046e04a01ccb1e00143f155012b30dd406fc008e2b,0x4104bb14a406fc008e2c,0x4a604bb0c3906fc008e2d,0x370478001b04b1047304b3000005360000017616850eac0ace009023,0x22204be0be30ace009025]
private def page431 : Pages := .branch page105 page430
private def page432 : Pages := .page #[0x302890000015001500002630002,0x28b00090246000002460002478002,0x291028e05260f1504f70004d5800a,0x287029102b102b0028e028d028f0526024601500f1502fe0f3e010203,0x28602b312140f3e010204,0x25102b300000f3e010205,0x2920295120d15d601e40004f10012,0x28f029502b5028602920291135315d60f3d1214120d05260f9e01840b,0x4802b714a40f9e01840c,0x28702b7028f0f9e01840d,0x29e029302b900480296029515ff1888122d14a422fd15d60fb8010613,0x1b902ba25800fb8010614,0x28f02ba13530fb8010615,0x29d02ac08b022b415b20004d0002a,0x2a402ac064722b40e360004f1002a,0x29b02a10bbd13c91f87000266802a]
private def page433 : Pages := .branch page431 page432
private def page434 : Pages := .page #[0x1af003b01ad0144019d00241acf1e00131d164e0f490f00050a008e2b,0x13701b00b71050a008e2d,0x38002b01ab0052018f018e095b0f000a3b0b401a7713800b02009233,0x2e01b21e000b02009234,0x18201b20ff70b02009235,0x3e003d01af003b01a30041167f1e001acf1e0018a514a4095c00943b,0x1b101b5107b095c00943d,0x13701ad0b71131d1e8f000266802a,0x2401ad0f00131d041d000247802a,0x20018,0x8001b901b70150004c0152202325801e8f254e14930adc0f7801862b,0x8101ba19f00f7801862c,0x1b3005212fe0b401e3e0002420032,0x1b301ab12fe0a3b08c20002478032,0x1ab0052000a004a018200040a3b0b40095b0b480ff707800bd8008c0b,0x1b301be12fe0bd8008c0c]
private def page435 : Pages := .page #[0x1603af1e00095e000614,0x399029303310048030b030a16831888124114a4231315c00fc0010613,0x3ae03b1257c0fc0010614,0x39e03a60697227e0df20004f1002a,0x396039b0bdd13e11fbf000266802a,0x26303ad039603b303ac03940577077c0bdd0df21ccb1588087c00062b,0x1603b51e00087c00062c,0x39b03b603ac0016039603ad13e115841ccb1e000bdd077c0670008a1b,0x26303b705770670008a1d,0x30b03ae03b403a6039903982313257c1fbf227e1683089a0ff401862b,0x29303b918880ff401862c,0x39e03b906970ff401862d,0x3b803b3035e01b3039b00520be70df2111512fe13e10b4009ac000a33,0x1ab03bc0a3b09ac000a35,0x3b403a6037d01bc039e039d1fbf227e1b511e3e069706bf0f5c018a33,0x3ba03be08940f5c018a34]
private def page436 : Pages := .branch page434 page435
private def page437 : Pages := .branch page433 page436
private def page438 : Pages := .branch page429 page437
private def page439 : Pages := .page #[0x4d046f32a41048010e2c,0x453046f1ff51048010e2d,0x370430001b0461003404630000058e00000190167f0ed00aa2009023,0x22204720be30aa2009025,0x38043601ab0052042e042d095b0e960a3b0b401c2112f60b2e009233,0x2e04741e000b2e009234,0x45a0474111f0b2e009235,0x476002e04730033003804301c4d1e0016851e00095b058e0960001243,0x43604770e960960001244,0x37047700000960001245,0x46e004104340040046c043212b314a41beb1e001c611a660406000e53,0x3b047a1e000406000e54,0x3e047b046c003b04340041167f19fa1c611e001beb14a4095c00943b,0x46e047c12b3095c00943d,0x47d00400476002e003e04361c0f1e001c4d1e00167f0e960bd600144b,0x47b047e19fa0bd600144c]
private def page440 : Pages := .branch page113 page439
private def page441 : Pages := .page #[0x259026f04d30be4008c0d,0x26a023b027001b3023100520bb30e7410b712fe13b90b400986000a33,0x1ab02710a3b0986000a35,0x268023e026e01bc023402331f6323001aef1e3e05bf05970eea018a33,0x26c027308c00eea018a34,0x1bd027308c20eea018a35,0x23c003b11d91e000c26000263003a,0x41023914a41bad0709000247803a,0x23c0041026a023b0239026711d914a40bb30e741bad15f407fe000e2b,0x272027813c107fe000e2d,0x279003b02720267023c023b1bbf1e0013c115f411d90e74063c008e2b,0x41027a14a4063c008e2c,0x26a027a0bb3063c008e2d,0x27702760275026c023f023e07090c26062708c02eeb23000fdc010e2b,0x4d027d32a40fdc010e2c,0x268027d1f630fdc010e2d]
private def page442 : Pages := .branch page440 page441
private def page443 : Pages := .page #[0x3b036f1e00021c000e54,0x3e03700367003b034e0041167f1be41bf71e001b8114a4095c00943b,0x36903711231095c00943d,0x35b030b167323131cc30004f4801a,0x363036b069322860df80004f1002a,0x35803600bd113d71fa9000266802a,0x26300130358037403730356057707800bd10df81cc31592087600062b,0x1603761e00087600062c,0x3600377037300160358001313d7158a1cc31e000bd107800660008a1b,0x263037805770660008a1d,0x30b01b90375036b035b035a231325801fa92286167308a00fec01862b,0x293037a18880fec01862c,0x363037a06930fec01862d,0x35e01ab11150a3b1b510002668032,0x3790374035e01b3036000520bd70df8111512fe13d70b4009a0000a33,0x1ab037e0a3b09a0000a35]
private def page444 : Pages := .branch page116 page443
private def page445 : Pages := .branch page442 page444
private def page446 : Pages := .page #[0x4c504ee09810380000c4d,0x4f004e90d010a4e000036]
private def page447 : Pages := .branch page120 page446
private def page448 : Pages := .page #[0x1ab02ef0a3b0992000a35,0x2e602d302ec01bc02cb02ca1f8d22a81b171e3e065106690f2c018a33,0x2ea02f108a80f2c018a34,0x1bd02f108c20f2c018a35,0x2d1003b120d1e000bf2000263003a,0x4102cf14a41bd90735000247803a,0x2d1004102e802e502cf02e4120d14a40bc30e2a1bd915a80810000e2b,0x2f002f613cd0810000e2d,0x2f7003b02f002e402d102e51bdd1e0013cd15a8120d0e2a0650008e2b,0x2e802f80bc30650008e2d,0x2f502f402f302ea02d402d307350bf2066908a82f8322a81006010e2b,0x4d02fa32a41006010e2c,0x2e602fa1f8d1006010e2d,0x38002b01ab005202d601b3095b0f000a3b0b401bdd12fe0b02009233,0x2ee02fd10ff0b02009235,0x3e003d02f7003b02d80041167f1e001bdd1e001b6914a4095c00943b]
private def page449 : Pages := .branch page447 page448
private def page450 : Pages := .page #[0x5201ef0b4009a8000c24,0x1e901cc01ee01b301c500520b990ec0109d12fe138d0b400972000a33,0x1ab01f10a3b0972000a35,0x1cd003b11551e000caa000263003a,0x4101ca14a41b3f069b000247803a,0x1cd004101e901cc01ca0144115514a40b990ec01b3f164e07e2000e2b,0x3b01f51e0007e2000e2c,0x1f201f513ad07e2000e2d,0x1f7003b01f201f601cd01cc1b8f1e0013ad161e11550ec0061c008e2b,0x4101f814a4061c008e2c,0x1e901f80b99061c008e2d,0x1f401f301e701eb01d001cf069b0caa04cd0a482cab24880f06010e2b,0x4d01fb32a40f06010e2c,0x1e601fb1eff0f06010e2d,0x38002b01ab005201b401b3095b0f000a3b0b401af912fe0b02009233,0x1ee01fe109d0b02009235]
private def page451 : Pages := .page #[0x3eb03ea03e903e303c903c8077b0b9e069d088a2feb22781034010e2b,0x4d03f032a41034010e2c,0x3dd03f01fcf1034010e2d,0x3ef004103cd004003ed03cb127714a41bbd1e001c311b08034a000e53,0x3b03f31e00034a000e54,0x3e03f403ed003b03cd0041167f1ab61c311e001bbd14a4095c00943b,0x3ef03f51277095c00943d,0x3f60040036e002e003e002b1bd31e001c171e00167f0f000bcc00144b,0x3f403f71ab60bcc00144c,0x3d3032e04ee0f5505330004d5800a,0x22c03d1071a0af81212000242000a,0x3f9022c0003028b024c02890533071a0000024609a9015009aa000203,0x3d103fb0af809aa000204,0x24c03d1000903fc03f9028b09a90af80000014e0533024604d8008203,0x22c03fd071a04d8008204,0x28703d302b102b0032e032d028f04ee024601500f5502be0f58010203]
private def page452 : Pages := .branch page450 page451
private def page453 : Pages := .branch page449 page452
private def page454 : Pages := .branch page445 page453
private def page455 : Pages := .branch page438 page454
private def page456 : Pages := .branch page422 page455
private def page457 : Pages := .branch page390 page456
private def data3 : Reader 11 := page457.read (by decide)
private def assumptions3 : List (Fact 11) := [(.bound 6 (.pos .x) 1440),(.bound 6 (.neg .x) (-1310))]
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
private theorem part3_1248 : Segment initial assumptions3 data3 1248 1266 := segment_of_test 1248 18 (by decide +kernel)
private theorem leaf3 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 6) (.pos .x) 1440) (hr2 : Upper (p 6) (.neg .x) (-1310)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions3) (read:=data3) (last:=1265) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part3_0 (append_segment part3_48 part3_96)) (append_segment part3_144 (append_segment part3_192 part3_240))) (append_segment (append_segment part3_288 (append_segment part3_336 part3_384)) (append_segment (append_segment part3_432 part3_480) (append_segment part3_528 part3_576)))) (append_segment (append_segment (append_segment part3_624 (append_segment part3_672 part3_720)) (append_segment (append_segment part3_768 part3_816) (append_segment part3_864 part3_912))) (append_segment (append_segment part3_960 (append_segment part3_1008 part3_1056)) (append_segment (append_segment part3_1104 part3_1152) (append_segment part3_1200 part3_1248))))) (by decide +kernel)
  unfold assumptions3
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page458 : Pages := .page #[0x76006600610069005f005e0b6b0dc80f8d12c814290d980978000a33,0x63008016600978000a34,0x5200800b410978000a35,0x52008100820063006100660b410ce814b916600f8d0dc8047e008c2b,0x7600830b6b047e008c2d,0x710070007d007c0073007e1f8b24281acf2060066101f50e26018a33,0x7200850afe0e26018a34,0x7f008507860e26018a35,0x670064123d1bc92e07000266803a,0x67003b123d1e000bc2000263003a,0x41006414a41bc90725000247803a,0x6700410076006600640063123d14a40b6b0dc81bc9166007ac000e2b,0x3b008b1e0007ac000e2c,0x82008b14b907ac000e2d,0x8d003b0082008c006700661c651e0014b91654123d0dc8079a008e2b,0x41008e14a4079a008e2c]
private def page459 : Pages := .branch page0 page458
private def page460 : Pages := .page #[0x90004100af008f008d00ab130514a40ba90d0a1c65160c07f4000e2b,0xba00c0150907f4000e2d,0xc1003b00ba00ab0090008f1cfd1e001509160c13050d0a07f8008e2b,0x4100c214a407f8008e2c,0xaf00c20ba907f8008e2d,0xbf00be00bd00b10093009207c10afa07f309ac2fb3227c10b0010e2b,0x4d00c532a410b0010e2c,0xa400c5202510b0010e2d,0x6d00b700030098000a0050040f072400000370095b01ec09a2000203,0x4a00c80b4809a2000204,0x900c8000009a2000205,0xd00a8006d00b70011004a0000019a040f072412b70b4809a200040b,0x9f00cb143409a200040c,0xca00cb09a109a200040d,0xca00cc00cd009f006d00a809a10a9213431434040f019a05aa008213,0xb700ce072405aa008214]
private def page461 : Pages := .branch page17 page460
private def page462 : Pages := .branch page459 page461
private def page463 : Pages := .page #[0x11009e12b709cc000615,0x7b009d009a0048009c0099154919f0105b14a4202317000dfc010613,0x9b00a124ec0dfc010614,0x4700a112b70dfc010615,0x7600820b6b14b92025000266802a,0x76008c0b6b16540ae8000263002a,0x8f00820d0a14b907af000247802a,0x82008c0011009f0076007514b9165412b714340b6b025c0b70008a13,0x8f00a70d0a0b70008a14,0xd00a700000b70008a15,0x6f007800a9008f00a0008c040f06ec0b6f0d0a1c83165407f400062b,0x1600aa1e0007f400062c,0x8200aa14b907f400062d,0x8200ab00ac001600a9007814b9160c1cad1e000b6f06ec079a008a1b,0x8f00ad0d0a079a008a1c,0x6f00ad040f079a008a1d]
private def page464 : Pages := .branch page33 page463
private def page465 : Pages := .page #[0x52005e005f0021003000240b410d98142916800eff0f00042c008c2b,0x5c00600b61042c008c2d,0x420041005c0024005600210eff14a40b610f001851168007a0000e2b,0x3b00621e0007a0000e2c,0x5f0062142907a0000e2d,0x64003b005f0063004200241bc91e00142916600eff0f0006dc008e2b,0x41006514a406dc008e2c,0x5c00650b6106dc008e2d,0x38002b0052005e00590058095b0f000b410d981995136a0b38009233,0x2e00681e000b38009234,0x6100680f8d0b38009235,0xa004a001100170005005b095b0b4812b714a40000039e0410008213,0x4006b07800410008214,0xd006b00000410008215,0x180016001100170014006c1c131e0012b714a4000003700410008613,0xd006e00000410008615]
private def page466 : Pages := .branch page464 page465
private def page467 : Pages := .branch page462 page466
private def page468 : Pages := .page #[0x76008e0b6b079a008e2d,0x8a0089008700720088007007250bc2069f0afe2e0724281028010e2b,0x4d009132a41028010e2c,0x7100911f8b1028010e2d,0x38002b00520081006a0069095b0f000b410ce81ac512c80b66009233,0x2e00941e000b66009234,0x8400940fe90b66009235,0xa004a00090050006d001e095b0b48000001ec040f05a40410008203,0x4009707800410008204,0x750017025c14a417000002420012,0x750011025c12b7105b0002478012,0x78001606ec1e0024ec000242001a,0x6f0018040f1c132023000266801a,0x6f0016040f1e0019f0000263001a,0x6f0078000d007500180017040f06ec0000025c1c1314a409cc000613,0x16009e1e0009cc000614]
private def page469 : Pages := .branch page65 page468
private def page470 : Pages := .page #[0x4a004f0b48095c000204,0x30050000001ec01ec0002630002,0xb41008031,0x2600240030002f002200290a950f000eff14a40eff0f000688000a33,0x5200530b410688000a35,0x42004100260024003c00210eff14a40a950f00167f16800688000e2b,0x54005511c90688000e2d,0x38002b005200290031002f095b0f000b410f00185b14a40a96009233,0x2e00571e000a96009234,0x3000570eff0a96009235,0x540021001100170026002511c9168012b714a40a95046a0b62008a13,0x24005a0f000b62008a14,0xd005a00000b62008a15,0x5c002400300058005400290b610f000eff136a11c90f0008e8000a33,0x21005d168008e8000a34,0x52005d0b4108e8000a35]
private def page471 : Pages := .page #[0xd00ce000005aa008215,0x6f00ae000d00cf00ac009f040f05700000017a1cad14340ab0000613,0x1600d11e000ab0000614,0xcd00d113430ab0000615,0xd3001600cd00d2006f00cf1df31e0013431350040f017a0558008613,0xae00d405700558008614,0xd00d400000558008615,0xb100c609ac21f415d00004d0002a,0xba00d700cd00d200af00d5150915d0134313500ba900180bb8008a13,0xd00d800000bb8008a15,0xd600ae00d900c300d300d7055705700bb70cac1df315d0097e00062b,0x1600da1e00097e00062c,0xba00da1509097e00062d,0xdc00161e871e0000001e]
private def page472 : Pages := .branch page470 page471
private def page473 : Pages := .branch page469 page472
private def page474 : Pages := .page #[0xa3009b00a40092007b00a520b324ec2025227c15490ae8104401862b,0x9d00b019f0104401862c,0xa600b007af104401862d,0x950081129a0ce81f820002420032,0x8400520fe90b411b2b0002668032,0x950052129a0b4107580002478032,0x520081000a004a008400040b410ce8095b0b480fe907800b76008c0b,0x9500b6129a0b76008c0c,0xaf008f00840095008200810ba90d0a0fe9129a14b90ce809c8000a33,0xab00b8160c09c8000a34,0x5200b80b4109c8000a35,0xa4009200b400b300a600862025227c1b2b1f8207af03270f4c018a33,0xb100bb09ac0f4c018a34,0xb500bb07580f4c018a35,0x90003b13051e000afa000263003a,0x41008d14a41c6507c1000247803a]
private def page475 : Pages := .branch page98 page474
private def page476 : Pages := .page #[0x6600630dc816602428000242002a,0x5c005f0b6114291f8b000266802a,0x5c00630b6116600afe000263002a,0x66005f0dc814290661000247802a,0x5f006300110017005c006c1429166012b714a40b6103700b6c008a13,0x6600740dc80b6c008a14,0xd007400000b6c008a15,0x5f00630018001600760013142916601c131e000b6b078006dc008a1b,0x6600770dc806dc008a1c,0x20018,0x4b007900710070004c00721c1325801f8b242814930afe0ee801862b,0x73007a06610ee801862d,0x69005e12c80d9820600002420032,0x6100520f8d0b411acf0002668032,0x61005e0f8d0d9801f50002630032,0x69005212c80b4107860002478032]
private def page477 : Pages := .branch page475 page476
private def page478 : Pages := .branch page473 page477
private def page479 : Pages := .branch page467 page478
private def data4 : Reader 11 := page479.read (by decide)
private def assumptions4 : List (Fact 11) := [(.bound 6 (.neg .x) (-1441))]
private theorem part4_0 : Segment initial assumptions4 data4 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part4_48 : Segment initial assumptions4 data4 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part4_96 : Segment initial assumptions4 data4 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part4_144 : Segment initial assumptions4 data4 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part4_192 : Segment initial assumptions4 data4 192 222 := segment_of_test 192 30 (by decide +kernel)
private theorem leaf4 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 6) (.neg .x) (-1441)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions4) (read:=data4) (last:=221) hs hd ?_ (append_segment (append_segment part4_0 part4_48) (append_segment part4_96 (append_segment part4_144 part4_192))) (by decide +kernel)
  unfold assumptions4
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 6) .x 1440 with hl1 | hr1
  · rcases alternatives (p 6) .x 1309 with hl2 | hr2
    · rcases alternatives (p 6) .y 2405 with hl3 | hr3
      · exact leaf1 p hs hd hl1 hl2 hl3
      · exact leaf2 p hs hd hl1 hl2 hr3
    · exact leaf3 p hs hd hl1 hr2
  · exact leaf4 p hs hd hr1
end CirclePackingQuarter.C000000000B0A050F

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000B0B040F
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v7 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v9 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v10 : Box := ⟨⟨2880,3840⟩,⟨2880,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
private def v11 : Box := ⟨⟨0,722⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v12 : Box := ⟨⟨1198,1682⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v13 : Box := ⟨⟨2396,2642⟩,⟨0,565⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v14 : Box := ⟨⟨3594,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v15 : Box := ⟨⟨1920,2880⟩,⟨1355,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v16 : Box := ⟨⟨0,722⟩,⟨1920,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v17 : Box := ⟨⟨1198,1920⟩,⟨1920,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v18 : Box := ⟨⟨0,565⟩,⟨3118,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v19 : Box := ⟨⟨1355,1920⟩,⟨3118,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v20 : Box := ⟨⟨0,484⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v21 : Box := ⟨⟨1198,1444⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v22 : Box := ⟨⟨2034,2880⟩,⟨1355,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v23 : Box := ⟨⟨0,565⟩,⟨1920,2413⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v24 : Box := ⟨⟨1355,1920⟩,⟨1920,2413⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v25 : Box := ⟨⟨2880,3840⟩,⟨1920,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v26 : Box := ⟨⟨0,466⟩,⟨3347,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v27 : Box := ⟨⟨1454,1920⟩,⟨3347,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v28 : Box := ⟨⟨2880,3840⟩,⟨3118,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩
private def v29 : Box := ⟨⟨0,246⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v30 : Box := ⟨⟨2396,2642⟩,⟨0,510⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v31 : Box := ⟨⟨2517,2880⟩,⟨1410,1864⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v32 : Box := ⟨⟨0,264⟩,⟨1920,2377⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v33 : Box := ⟨⟨1454,1718⟩,⟨1920,2377⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v34 : Box := ⟨⟨3432,3840⟩,⟨2188,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v35 : Box := ⟨⟨0,466⟩,⟨3383,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v36 : Box := ⟨⟨1454,1920⟩,⟨3383,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v37 : Box := ⟨⟨0,246⟩,⟨0,865⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v38 : Box := ⟨⟨1198,1444⟩,⟨520,933⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v39 : Box := ⟨⟨2396,2642⟩,⟨0,407⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v40 : Box := ⟨⟨3594,3840⟩,⟨520,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v41 : Box := ⟨⟨2683,2864⟩,⟨1457,1809⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v42 : Box := ⟨⟨1454,1651⟩,⟨2025,2377⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v43 : Box := ⟨⟨3659,3840⟩,⟨2188,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v44 : Box := ⟨⟨0,225⟩,⟨0,865⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v45 : Box := ⟨⟨1219,1423⟩,⟨575,933⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v46 : Box := ⟨⟨2438,2642⟩,⟨0,158⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v47 : Box := ⟨⟨3841,3840⟩,⟨625,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v48 : Box := ⟨⟨2683,2682⟩,⟨1475,1633⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v49 : Box := ⟨⟨3659,3840⟩,⟨2466,2642⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
def initial : Vector Box 11 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10],rfl⟩
private def e1 : List (Edit 11) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 2 4 .y 1355,.pair 5 6 .x 1198,.pair 5 8 .y 1198,.pair 6 9 .y 1198,.pair 8 9 .x 1355]
private def s1 : Vector Box 11 := ⟨#[v11,v12,v13,v14,v15,v16,v17,v7,v18,v19,v10],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 11) := [.pair 7 10 .y 1198,.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 6 4 .x 836,.pair 5 6 .x 1355,.pair 5 8 .y 1427,.pair 6 9 .y 1427,.pair 8 9 .x 1454]
private def s2 : Vector Box 11 := ⟨#[v20,v21,v13,v14,v22,v23,v24,v25,v26,v27,v28],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 11) := [.pair 0 1 .x 1198,.pair 2 4 .y 1410,.pair 6 4 .x 1162,.pair 5 6 .x 1454,.pair 4 7 .x 915,.pair 4 7 .y 778,.pair 5 8 .y 1463,.pair 6 9 .y 1463]
private def s3 : Vector Box 11 := ⟨#[v29,v21,v30,v14,v31,v32,v33,v34,v35,v36,v28],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
private def e4 : List (Edit 11) := [.pair 2 1 .y 520,.pair 2 3 .y 520,.pair 2 4 .y 1457,.pair 0 5 .y 1512,.pair 1 6 .y 1444,.pair 6 4 .x 1229,.pair 4 6 .y 568,.pair 4 7 .x 976]
private def s4 : Vector Box 11 := ⟨#[v37,v38,v39,v40,v41,v32,v42,v43,v35,v36,v28],rfl⟩
private theorem c4 : e4.foldl (perform 1536) s3 = s4 := by decide +kernel
private def e5 : List (Edit 11) := [.pair 4 7 .y 1009,.pair 0 1 .x 1219,.pair 1 2 .x 1219,.pair 2 1 .y 575,.pair 2 3 .x 1198,.pair 2 3 .y 625,.pair 2 4 .y 1475,.pair 4 3 .x 1158]
private def s5 : Vector Box 11 := ⟨#[v44,v45,v46,v47,v48,v32,v42,v49,v35,v36,v28],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have h4 := edits_sound h3 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have inv : ((s5[3]).span .x).hi < ((s5[3]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h5 3) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C000000000B0B040F

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids23515 : Vector (Fin 16) 11 := ⟨#[0,1,3,4,6,7,8,9,11,12,14],rfl⟩
theorem no23515 (b : BitVec 16) (h : Realizes b) : (b &&& 23515) ≠ 23515 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨false,false,false,0,0⟩ ids23515
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids48565 : Vector (Fin 16) 11 := ⟨#[12,13,15,8,10,11,4,5,7,0,2],rfl⟩
theorem no48565 (b : BitVec 16) (h : Realizes b) : (b &&& 48565) ≠ 48565 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨false,false,true,0,3⟩ ids48565
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids44477 : Vector (Fin 16) 11 := ⟨#[3,2,0,7,5,4,11,10,8,15,13],rfl⟩
theorem no44477 (b : BitVec 16) (h : Realizes b) : (b &&& 44477) ≠ 44477 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨false,true,false,3,0⟩ ids44477
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids56282 : Vector (Fin 16) 11 := ⟨#[15,14,12,11,9,8,7,6,4,3,1],rfl⟩
theorem no56282 (b : BitVec 16) (h : Realizes b) : (b &&& 56282) ≠ 56282 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨false,true,true,3,3⟩ ids56282
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids31327 : Vector (Fin 16) 11 := ⟨#[0,4,12,1,9,13,2,6,14,3,11],rfl⟩
theorem no31327 (b : BitVec 16) (h : Realizes b) : (b &&& 31327) ≠ 31327 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨true,false,false,0,0⟩ ids31327
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids62887 : Vector (Fin 16) 11 := ⟨#[12,8,0,13,5,1,14,10,2,15,7],rfl⟩
theorem no62887 (b : BitVec 16) (h : Realizes b) : (b &&& 62887) ≠ 62887 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨true,false,true,0,3⟩ ids62887
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids58799 : Vector (Fin 16) 11 := ⟨#[3,7,15,2,10,14,1,5,13,0,8],rfl⟩
theorem no58799 (b : BitVec 16) (h : Realizes b) : (b &&& 58799) ≠ 58799 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨true,true,false,3,0⟩ ids58799
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
private def ids64094 : Vector (Fin 16) 11 := ⟨#[15,11,3,14,6,2,13,9,1,12,4],rfl⟩
theorem no64094 (b : BitVec 16) (h : Realizes b) : (b &&& 64094) ≠ 64094 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000050B0D0B.initial)
    ⟨true,true,true,3,3⟩ ids64094
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000050B0D0B.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids46557 : Vector (Fin 16) 11 := ⟨#[0,2,3,4,6,7,8,10,12,13,15],rfl⟩
theorem no46557 (b : BitVec 16) (h : Realizes b) : (b &&& 46557) ≠ 46557 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨false,false,false,0,0⟩ ids46557
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids56667 : Vector (Fin 16) 11 := ⟨#[12,14,15,8,10,11,4,6,0,1,3],rfl⟩
theorem no56667 (b : BitVec 16) (h : Realizes b) : (b &&& 56667) ≠ 56667 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨false,false,true,0,3⟩ ids56667
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids55995 : Vector (Fin 16) 11 := ⟨#[3,1,0,7,5,4,11,9,15,14,12],rfl⟩
theorem no55995 (b : BitVec 16) (h : Realizes b) : (b &&& 55995) ≠ 55995 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨false,true,false,3,0⟩ ids55995
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids48045 : Vector (Fin 16) 11 := ⟨#[15,13,12,11,9,8,7,5,3,2,0],rfl⟩
theorem no48045 (b : BitVec 16) (h : Realizes b) : (b &&& 48045) ≠ 48045 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨false,true,true,3,3⟩ ids48045
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids46991 : Vector (Fin 16) 11 := ⟨#[0,8,12,1,9,13,2,10,3,7,15],rfl⟩
theorem no46991 (b : BitVec 16) (h : Realizes b) : (b &&& 46991) ≠ 46991 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨true,false,false,0,0⟩ ids46991
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids63611 : Vector (Fin 16) 11 := ⟨#[12,4,0,13,5,1,14,6,15,11,3],rfl⟩
theorem no63611 (b : BitVec 16) (h : Realizes b) : (b &&& 63611) ≠ 63611 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨true,false,true,0,3⟩ ids63611
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids56863 : Vector (Fin 16) 11 := ⟨#[3,11,15,2,10,14,1,9,0,4,12],rfl⟩
theorem no56863 (b : BitVec 16) (h : Realizes b) : (b &&& 56863) ≠ 56863 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨true,true,false,3,0⟩ ids56863
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
private def ids61933 : Vector (Fin 16) 11 := ⟨#[15,7,3,14,6,2,13,5,12,8,0],rfl⟩
theorem no61933 (b : BitVec 16) (h : Realizes b) : (b &&& 61933) ≠ 61933 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B050D0D.initial)
    ⟨true,true,true,3,3⟩ ids61933
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B050D0D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids47549 : Vector (Fin 16) 11 := ⟨#[0,2,3,4,5,7,8,11,12,13,15],rfl⟩
theorem no47549 (b : BitVec 16) (h : Realizes b) : (b &&& 47549) ≠ 47549 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨false,false,false,0,0⟩ ids47549
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids56219 : Vector (Fin 16) 11 := ⟨#[12,14,15,8,9,11,4,7,0,1,3],rfl⟩
theorem no56219 (b : BitVec 16) (h : Realizes b) : (b &&& 56219) ≠ 56219 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨false,false,true,0,3⟩ ids56219
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids55771 : Vector (Fin 16) 11 := ⟨#[3,1,0,7,6,4,11,8,15,14,12],rfl⟩
theorem no55771 (b : BitVec 16) (h : Realizes b) : (b &&& 55771) ≠ 55771 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨false,true,false,3,0⟩ ids55771
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids48541 : Vector (Fin 16) 11 := ⟨#[15,13,12,11,10,8,7,4,3,2,0],rfl⟩
theorem no48541 (b : BitVec 16) (h : Realizes b) : (b &&& 48541) ≠ 48541 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨false,true,true,3,3⟩ ids48541
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids61871 : Vector (Fin 16) 11 := ⟨#[0,8,12,1,5,13,2,14,3,7,15],rfl⟩
theorem no61871 (b : BitVec 16) (h : Realizes b) : (b &&& 61871) ≠ 61871 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨true,false,false,0,0⟩ ids61871
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids64031 : Vector (Fin 16) 11 := ⟨#[12,4,0,13,9,1,14,2,15,11,3],rfl⟩
theorem no64031 (b : BitVec 16) (h : Realizes b) : (b &&& 64031) ≠ 64031 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨true,false,true,0,3⟩ ids64031
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids63583 : Vector (Fin 16) 11 := ⟨#[3,11,15,2,6,14,1,13,0,4,12],rfl⟩
theorem no63583 (b : BitVec 16) (h : Realizes b) : (b &&& 63583) ≠ 63583 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨true,true,false,3,0⟩ ids63583
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
private def ids62863 : Vector (Fin 16) 11 := ⟨#[15,7,3,14,10,2,13,1,12,8,0],rfl⟩
theorem no62863 (b : BitVec 16) (h : Realizes b) : (b &&& 62863) ≠ 62863 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B090B0D.initial)
    ⟨true,true,true,3,3⟩ ids62863
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B090B0D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids47711 : Vector (Fin 16) 11 := ⟨#[0,1,2,3,4,6,9,11,12,13,15],rfl⟩
theorem no47711 (b : BitVec 16) (h : Realizes b) : (b &&& 47711) ≠ 47711 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨false,false,false,0,0⟩ ids47711
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids62891 : Vector (Fin 16) 11 := ⟨#[12,13,14,15,8,10,5,7,0,1,3],rfl⟩
theorem no62891 (b : BitVec 16) (h : Realizes b) : (b &&& 62891) ≠ 62891 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨false,false,true,0,3⟩ ids62891
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids54703 : Vector (Fin 16) 11 := ⟨#[3,2,1,0,7,5,10,8,15,14,12],rfl⟩
theorem no54703 (b : BitVec 16) (h : Realizes b) : (b &&& 54703) ≠ 54703 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨false,true,false,3,0⟩ ids54703
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids64093 : Vector (Fin 16) 11 := ⟨#[15,14,13,12,11,9,6,4,3,2,0],rfl⟩
theorem no64093 (b : BitVec 16) (h : Realizes b) : (b &&& 64093) ≠ 64093 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨false,true,true,3,3⟩ ids64093
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids54235 : Vector (Fin 16) 11 := ⟨#[0,4,8,12,1,9,6,14,3,7,15],rfl⟩
theorem no54235 (b : BitVec 16) (h : Realizes b) : (b &&& 54235) ≠ 54235 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨true,false,false,0,0⟩ ids54235
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids48445 : Vector (Fin 16) 11 := ⟨#[12,8,4,0,13,5,10,2,15,11,3],rfl⟩
theorem no48445 (b : BitVec 16) (h : Realizes b) : (b &&& 48445) ≠ 48445 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨true,false,true,0,3⟩ ids48445
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids48317 : Vector (Fin 16) 11 := ⟨#[3,7,11,15,2,10,5,13,0,4,12],rfl⟩
theorem no48317 (b : BitVec 16) (h : Realizes b) : (b &&& 48317) ≠ 48317 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨true,true,false,3,0⟩ ids48317
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
private def ids56267 : Vector (Fin 16) 11 := ⟨#[15,11,7,3,14,6,9,1,12,8,0],rfl⟩
theorem no56267 (b : BitVec 16) (h : Realizes b) : (b &&& 56267) ≠ 56267 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0A050F.initial)
    ⟨true,true,true,3,3⟩ ids56267
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0A050F.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids47951 : Vector (Fin 16) 11 := ⟨#[0,1,2,3,6,8,9,11,12,13,15],rfl⟩
theorem no47951 (b : BitVec 16) (h : Realizes b) : (b &&& 47951) ≠ 47951 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨false,false,false,0,0⟩ ids47951
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids62651 : Vector (Fin 16) 11 := ⟨#[12,13,14,15,10,4,5,7,0,1,3],rfl⟩
theorem no62651 (b : BitVec 16) (h : Realizes b) : (b &&& 62651) ≠ 62651 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨false,false,true,0,3⟩ ids62651
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids56623 : Vector (Fin 16) 11 := ⟨#[3,2,1,0,5,11,10,8,15,14,12],rfl⟩
theorem no56623 (b : BitVec 16) (h : Realizes b) : (b &&& 56623) ≠ 56623 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨false,true,false,3,0⟩ ids56623
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids62173 : Vector (Fin 16) 11 := ⟨#[15,14,13,12,9,7,6,4,3,2,0],rfl⟩
theorem no62173 (b : BitVec 16) (h : Realizes b) : (b &&& 62173) ≠ 62173 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨false,true,true,3,3⟩ ids62173
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids54237 : Vector (Fin 16) 11 := ⟨#[0,4,8,12,9,2,6,14,3,7,15],rfl⟩
theorem no54237 (b : BitVec 16) (h : Realizes b) : (b &&& 54237) ≠ 54237 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨true,false,false,0,0⟩ ids54237
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids56637 : Vector (Fin 16) 11 := ⟨#[12,8,4,0,5,14,10,2,15,11,3],rfl⟩
theorem no56637 (b : BitVec 16) (h : Realizes b) : (b &&& 56637) ≠ 56637 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨true,false,true,0,3⟩ ids56637
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids48315 : Vector (Fin 16) 11 := ⟨#[3,7,11,15,10,1,5,13,0,4,12],rfl⟩
theorem no48315 (b : BitVec 16) (h : Realizes b) : (b &&& 48315) ≠ 48315 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨true,true,false,3,0⟩ ids48315
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
private def ids48075 : Vector (Fin 16) 11 := ⟨#[15,11,7,3,6,13,9,1,12,8,0],rfl⟩
theorem no48075 (b : BitVec 16) (h : Realizes b) : (b &&& 48075) ≠ 48075 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B0B040F.initial)
    ⟨true,true,true,3,3⟩ ids48075
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B0B040F.impossible h
end CirclePackingQuarterSmall

theorem solution (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 23515) ≠ 23515) ∧ ((b &&& 31327) ≠ 31327)) ∧ (((b &&& 44477) ≠ 44477) ∧ (((b &&& 46557) ≠ 46557) ∧ ((b &&& 46991) ≠ 46991)))) ∧ ((((b &&& 47549) ≠ 47549) ∧ ((b &&& 47711) ≠ 47711)) ∧ (((b &&& 47951) ≠ 47951) ∧ (((b &&& 48045) ≠ 48045) ∧ ((b &&& 48075) ≠ 48075))))) ∧ (((((b &&& 48315) ≠ 48315) ∧ ((b &&& 48317) ≠ 48317)) ∧ (((b &&& 48445) ≠ 48445) ∧ (((b &&& 48541) ≠ 48541) ∧ ((b &&& 48565) ≠ 48565)))) ∧ ((((b &&& 54235) ≠ 54235) ∧ ((b &&& 54237) ≠ 54237)) ∧ (((b &&& 54703) ≠ 54703) ∧ (((b &&& 55771) ≠ 55771) ∧ ((b &&& 55995) ≠ 55995)))))) ∧ ((((((b &&& 56219) ≠ 56219) ∧ ((b &&& 56267) ≠ 56267)) ∧ (((b &&& 56282) ≠ 56282) ∧ (((b &&& 56623) ≠ 56623) ∧ ((b &&& 56637) ≠ 56637)))) ∧ ((((b &&& 56667) ≠ 56667) ∧ ((b &&& 56863) ≠ 56863)) ∧ (((b &&& 58799) ≠ 58799) ∧ (((b &&& 61871) ≠ 61871) ∧ ((b &&& 61933) ≠ 61933))))) ∧ (((((b &&& 62173) ≠ 62173) ∧ ((b &&& 62651) ≠ 62651)) ∧ (((b &&& 62863) ≠ 62863) ∧ (((b &&& 62887) ≠ 62887) ∧ ((b &&& 62891) ≠ 62891)))) ∧ ((((b &&& 63583) ≠ 63583) ∧ ((b &&& 63611) ≠ 63611)) ∧ (((b &&& 64031) ≠ 64031) ∧ (((b &&& 64093) ≠ 64093) ∧ ((b &&& 64094) ≠ 64094))))))) := by
  exact ⟨⟨⟨⟨⟨CirclePackingQuarterSmall.no23515 b h,CirclePackingQuarterSmall.no31327 b h⟩,⟨CirclePackingQuarterSmall.no44477 b h,⟨CirclePackingQuarterSmall.no46557 b h,CirclePackingQuarterSmall.no46991 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no47549 b h,CirclePackingQuarterSmall.no47711 b h⟩,⟨CirclePackingQuarterSmall.no47951 b h,⟨CirclePackingQuarterSmall.no48045 b h,CirclePackingQuarterSmall.no48075 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no48315 b h,CirclePackingQuarterSmall.no48317 b h⟩,⟨CirclePackingQuarterSmall.no48445 b h,⟨CirclePackingQuarterSmall.no48541 b h,CirclePackingQuarterSmall.no48565 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no54235 b h,CirclePackingQuarterSmall.no54237 b h⟩,⟨CirclePackingQuarterSmall.no54703 b h,⟨CirclePackingQuarterSmall.no55771 b h,CirclePackingQuarterSmall.no55995 b h⟩⟩⟩⟩⟩,⟨⟨⟨⟨CirclePackingQuarterSmall.no56219 b h,CirclePackingQuarterSmall.no56267 b h⟩,⟨CirclePackingQuarterSmall.no56282 b h,⟨CirclePackingQuarterSmall.no56623 b h,CirclePackingQuarterSmall.no56637 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no56667 b h,CirclePackingQuarterSmall.no56863 b h⟩,⟨CirclePackingQuarterSmall.no58799 b h,⟨CirclePackingQuarterSmall.no61871 b h,CirclePackingQuarterSmall.no61933 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no62173 b h,CirclePackingQuarterSmall.no62651 b h⟩,⟨CirclePackingQuarterSmall.no62863 b h,⟨CirclePackingQuarterSmall.no62887 b h,CirclePackingQuarterSmall.no62891 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no63583 b h,CirclePackingQuarterSmall.no63611 b h⟩,⟨CirclePackingQuarterSmall.no64031 b h,⟨CirclePackingQuarterSmall.no64093 b h,CirclePackingQuarterSmall.no64094 b h⟩⟩⟩⟩⟩⟩
