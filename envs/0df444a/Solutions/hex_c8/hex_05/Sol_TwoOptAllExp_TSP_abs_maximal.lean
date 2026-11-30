-- Prove2me | solution 1 for TwoOptAllExp.TSP.abs_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:43:14.337056+00:00
-- url     : https://prove2.me/submissions/8b877091-8103-40b3-b7cf-33bbb58ab483

import Mathlib
import Theorems.hex_a3.hex_02.Thm_TwoOptAllExp_TSP_abs_canonical
import Definitions.hex_0d.hex_ec.Def_TwoOptAllExp_TSP_AbsDyn

namespace TwoOptAllExp.TSP

/-! ## Local layer model -/

/-- A layer state `(A, B, D, E)`; layer `0` is encoded as `(A₀, B₀, C₀, 0)`. -/
abbrev absF_LS : Type := ℕ × ℕ × ℕ × ℕ

def absF_Z : absF_LS := (0, 0, 0, 0)

/-- Allowed adjacent layer pairs `(j = 0, layer j+1, layer j)` of reachable states. -/
def absF_pairT : List (Bool × absF_LS × absF_LS) :=
  [(false, (0, 0, 0, 0), (0, 0, 0, 0)),
   (false, (0, 1, 0, 0), (0, 0, 0, 0)),
   (false, (0, 1, 0, 3), (0, 0, 0, 0)),
   (false, (0, 1, 0, 3), (0, 1, 0, 0)),
   (false, (0, 1, 0, 3), (0, 1, 0, 3)),
   (false, (0, 1, 0, 3), (0, 1, 0, 4)),
   (false, (0, 1, 0, 3), (0, 1, 1, 2)),
   (false, (0, 1, 0, 3), (0, 1, 2, 2)),
   (false, (0, 1, 0, 3), (0, 1, 2, 3)),
   (false, (0, 1, 0, 3), (1, 1, 1, 2)),
   (false, (0, 1, 0, 4), (0, 0, 0, 0)),
   (false, (0, 1, 0, 4), (0, 1, 0, 0)),
   (false, (0, 1, 0, 4), (0, 1, 0, 3)),
   (false, (0, 1, 0, 4), (0, 1, 0, 4)),
   (false, (0, 1, 0, 4), (0, 1, 1, 2)),
   (false, (0, 1, 0, 4), (0, 1, 2, 2)),
   (false, (0, 1, 0, 4), (0, 1, 2, 3)),
   (false, (0, 1, 0, 4), (1, 1, 1, 2)),
   (false, (0, 1, 1, 2), (0, 0, 0, 0)),
   (false, (0, 1, 2, 2), (0, 0, 0, 0)),
   (false, (0, 1, 2, 2), (1, 0, 0, 0)),
   (false, (0, 1, 2, 2), (1, 0, 0, 1)),
   (false, (0, 1, 2, 2), (1, 0, 1, 1)),
   (false, (0, 1, 2, 2), (1, 0, 1, 2)),
   (false, (0, 1, 2, 2), (1, 1, 1, 2)),
   (false, (0, 1, 2, 3), (1, 1, 1, 2)),
   (false, (1, 0, 0, 0), (0, 0, 0, 0)),
   (false, (1, 0, 0, 0), (1, 0, 0, 0)),
   (false, (1, 0, 0, 0), (1, 0, 0, 1)),
   (false, (1, 0, 0, 0), (1, 0, 1, 1)),
   (false, (1, 0, 0, 0), (1, 0, 1, 2)),
   (false, (1, 0, 0, 0), (1, 1, 1, 2)),
   (false, (1, 0, 0, 1), (1, 1, 1, 2)),
   (false, (1, 0, 1, 1), (0, 0, 0, 0)),
   (false, (1, 0, 1, 1), (0, 1, 0, 0)),
   (false, (1, 0, 1, 1), (0, 1, 0, 3)),
   (false, (1, 0, 1, 1), (0, 1, 0, 4)),
   (false, (1, 0, 1, 1), (0, 1, 1, 2)),
   (false, (1, 0, 1, 1), (0, 1, 2, 2)),
   (false, (1, 0, 1, 1), (0, 1, 2, 3)),
   (false, (1, 0, 1, 1), (1, 1, 1, 2)),
   (false, (1, 0, 1, 2), (0, 0, 0, 0)),
   (false, (1, 1, 1, 2), (0, 0, 0, 0)),
   (true, (0, 0, 0, 0), (0, 0, 0, 0)),
   (true, (0, 1, 0, 0), (0, 0, 0, 0)),
   (true, (0, 1, 0, 3), (0, 0, 0, 0)),
   (true, (0, 1, 0, 3), (0, 1, 0, 0)),
   (true, (0, 1, 0, 3), (0, 1, 1, 0)),
   (true, (0, 1, 0, 3), (1, 1, 1, 0)),
   (true, (0, 1, 0, 4), (0, 0, 0, 0)),
   (true, (0, 1, 0, 4), (0, 1, 0, 0)),
   (true, (0, 1, 0, 4), (0, 1, 1, 0)),
   (true, (0, 1, 0, 4), (1, 1, 1, 0)),
   (true, (0, 1, 1, 2), (0, 0, 0, 0)),
   (true, (0, 1, 2, 2), (0, 0, 0, 0)),
   (true, (0, 1, 2, 2), (1, 0, 0, 0)),
   (true, (0, 1, 2, 2), (1, 0, 1, 0)),
   (true, (0, 1, 2, 2), (1, 1, 1, 0)),
   (true, (0, 1, 2, 3), (1, 1, 1, 0)),
   (true, (1, 0, 0, 0), (0, 0, 0, 0)),
   (true, (1, 0, 0, 0), (1, 0, 0, 0)),
   (true, (1, 0, 0, 0), (1, 0, 1, 0)),
   (true, (1, 0, 0, 0), (1, 1, 1, 0)),
   (true, (1, 0, 0, 1), (1, 1, 1, 0)),
   (true, (1, 0, 1, 1), (0, 0, 0, 0)),
   (true, (1, 0, 1, 1), (0, 1, 0, 0)),
   (true, (1, 0, 1, 1), (0, 1, 1, 0)),
   (true, (1, 0, 1, 1), (1, 1, 1, 0)),
   (true, (1, 0, 1, 2), (0, 0, 0, 0)),
   (true, (1, 1, 1, 2), (0, 0, 0, 0))]

/-- Allowed top layers `(n = 1, layer n-1)` of reachable states. -/
def absF_topT : List (Bool × absF_LS) :=
  [(false, (0, 0, 0, 0)),
   (false, (1, 0, 0, 0)),
   (false, (1, 0, 0, 1)),
   (false, (1, 0, 1, 1)),
   (false, (1, 0, 1, 2)),
   (false, (1, 1, 1, 2)),
   (true, (0, 0, 0, 0)),
   (true, (1, 0, 0, 0)),
   (true, (1, 0, 1, 0)),
   (true, (1, 1, 1, 0))]

/-- Pairs at which the next ordinary change lies above the cut. -/
def absF_tokT : List (Bool × absF_LS × absF_LS) :=
  [(false, (0, 0, 0, 0), (0, 0, 0, 0)),
   (false, (0, 1, 0, 0), (0, 0, 0, 0)),
   (false, (0, 1, 0, 3), (0, 0, 0, 0)),
   (false, (0, 1, 0, 4), (0, 0, 0, 0)),
   (false, (0, 1, 1, 2), (0, 0, 0, 0)),
   (false, (0, 1, 2, 2), (1, 1, 1, 2)),
   (false, (0, 1, 2, 3), (1, 1, 1, 2)),
   (false, (1, 0, 0, 0), (1, 1, 1, 2)),
   (false, (1, 0, 0, 1), (1, 1, 1, 2)),
   (false, (1, 0, 1, 1), (0, 0, 0, 0)),
   (false, (1, 0, 1, 2), (0, 0, 0, 0)),
   (false, (1, 1, 1, 2), (0, 0, 0, 0)),
   (true, (0, 0, 0, 0), (0, 0, 0, 0)),
   (true, (0, 1, 0, 0), (0, 0, 0, 0)),
   (true, (0, 1, 0, 3), (0, 0, 0, 0)),
   (true, (0, 1, 0, 4), (0, 0, 0, 0)),
   (true, (0, 1, 1, 2), (0, 0, 0, 0)),
   (true, (0, 1, 2, 2), (1, 1, 1, 0)),
   (true, (0, 1, 2, 3), (1, 1, 1, 0)),
   (true, (1, 0, 0, 0), (1, 1, 1, 0)),
   (true, (1, 0, 0, 1), (1, 1, 1, 0)),
   (true, (1, 0, 1, 1), (0, 0, 0, 0)),
   (true, (1, 0, 1, 2), (0, 0, 0, 0)),
   (true, (1, 1, 1, 2), (0, 0, 0, 0))]

def absF_pB (f : Bool) (u l : absF_LS) : Bool := absF_pairT.contains (f, u, l)
def absF_tB (f : Bool) (x : absF_LS) : Bool := absF_topT.contains (f, x)
def absF_kB (f : Bool) (u l : absF_LS) : Bool := absF_tokT.contains (f, u, l)

/-- Component `c` of a layer state. -/
def absF_comp (x : absF_LS) : ℕ → ℕ
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | _ => x.2.2.2

/-- Set component `c` of a layer state. -/
def absF_setc (x : absF_LS) (c r : ℕ) : absF_LS :=
  match c with
  | 0 => (r, x.2)
  | 1 => (x.1, r, x.2.2)
  | 2 => (x.1, x.2.1, r, x.2.2.2)
  | _ => (x.1, x.2.1, x.2.2.1, r)

/-- Local validity of a layer `y` with previous `B` value `bp` (Lemma 11 conditions). -/
def absF_VLP (bp : ℕ) (y : absF_LS) : Prop :=
  (y.2.2.1, y.2.2.2) ∉ ([(0, 2), (1, 0), (1, 3), (2, 1), (2, 4)] : List (ℕ × ℕ)) ∧
    (y.2.2.1 = 2 → y.1 = 0) ∧ (y.2.2.2 = 2 → (bp, y.2.1) ≠ (1, 0)) ∧
    (y.2.2.2 = 3 ∨ y.2.2.2 = 4 → y.2.1 = 1)

instance (bp : ℕ) (y : absF_LS) : Decidable (absF_VLP bp y) := by
  unfold absF_VLP; infer_instance

def absF_VL (bp : ℕ) (y : absF_LS) : Bool := decide (absF_VLP bp y)

def absF_p120 : List (ℕ × ℕ) := [(1, 2), (1, 0), (2, 0)]
def absF_p13402 : List (ℕ × ℕ) :=
  [(1, 3), (1, 4), (1, 0), (1, 2), (3, 4), (3, 0), (3, 2), (4, 0), (4, 2), (0, 2)]
def absF_p01234 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Local version of Table 5 for component `c` of layer `x`. -/
def absF_t5 (bot top : Bool) (lo x hi : absF_LS) (c r : ℕ) : Bool :=
  match c with
  | 0 =>
    if top then (x.1 == 0 && r == 1)
    else ((x.1 == 0 && r == 1 && ([(0, 2), (1, 0)] : List (ℕ × ℕ)).contains (hi.1, hi.2.2.1)) ||
      (x.1 == 1 && r == 0 && ([(0, 0), (0, 1), (1, 1)] : List (ℕ × ℕ)).contains (hi.1, hi.2.2.1)))
  | 1 =>
    if bot then ((x.2.1 == 0 && r == 1 && x.2.2.1 == 1) || (x.2.1 == 1 && r == 0 && x.2.2.1 == 0))
    else ((x.2.1 == 0 && r == 1 && x.2.2.2 == 2) ||
      (x.2.1 == 1 && r == 0 && (x.2.2.2 == 0 || x.2.2.2 == 1)))
  | 2 =>
    if bot then ((x.2.2.1 == 0 && r == 1 && x.1 == 1) || (x.2.2.1 == 1 && r == 0 && x.1 == 0))
    else ((absF_p120.contains (x.2.2.1, r) && x.1 == 0) || (x.2.2.1 == 0 && r == 1 && x.1 == 1))
  | _ =>
    if bot then false
    else ((absF_p120.contains (x.2.2.2, r) && (lo.2.1 == 0 && x.2.1 == 0)) ||
      (absF_p13402.contains (x.2.2.2, r) && (lo.2.1 == 0 && x.2.1 == 1)) ||
      (x.2.2.2 == 0 && r == 1 && (lo.2.1 == 1 && x.2.1 == 0)) ||
      (absF_p01234.contains (x.2.2.2, r) && (lo.2.1 == 1 && x.2.1 == 1)))

def absF_nv (bot : Bool) : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => if bot then 2 else 3
  | _ => if bot then 0 else 5

def absF_excB (r r' : ℕ) : Bool := ([(0, 3), (3, 0), (1, 4), (4, 1)] : List (ℕ × ℕ)).contains (r, r')

/-- Local availability of the change of component `c` of layer `x` to `r`. -/
def absF_av (bot top : Bool) (lo x hi : absF_LS) (c r : ℕ) : Bool :=
  r != absF_comp x c && decide (r < absF_nv bot c) && absF_t5 bot top lo x hi c r &&
    !(c == 3 && absF_excB (absF_comp x 3) r) &&
    (bot || absF_VL lo.2.1 (absF_setc x c r)) && (top || absF_VL (absF_setc x c r).2.1 hi)

/-- Quantify over all candidate moves. -/
def absF_allM (q : ℕ → ℕ → Bool) : Bool :=
  (List.range 4).all fun c => (List.range 5).all fun r => q c r

/-! ## Window enumerations -/

/-- All windows `(bot, top, f, lo, x, hi)` of one layer. -/
def absF_forW3 (P : Bool → Bool → Bool → absF_LS → absF_LS → absF_LS → Bool) : Bool :=
  absF_topT.all (fun t => !t.1 || P true true false absF_Z t.2 absF_Z) &&
  absF_pairT.all (fun t => !t.1 || P true false false absF_Z t.2.2 t.2.1) &&
  absF_pairT.all (fun t => (!absF_tB false t.2.1 || P false true t.1 t.2.2 t.2.1 absF_Z) &&
    absF_pairT.all (fun u => u.1 || u.2.2 != t.2.1 || P false false t.1 t.2.2 t.2.1 u.2.1))

def absF_L1 (bot top f : Bool) (lo x hi : absF_LS) : Bool :=
  absF_allM fun c r => !absF_av bot top lo x hi c r ||
    ((bot || absF_pB f (absF_setc x c r) lo) &&
      (if top then absF_tB bot (absF_setc x c r) else absF_pB bot hi (absF_setc x c r)))

set_option maxRecDepth 100000 in
theorem absF_chkL1 : absF_forW3 absF_L1 = true := by decide


def absF_isE4 (c r : ℕ) : Bool := c == 3 && r == 4

def absF_L2 (bot top _f : Bool) (lo x hi : absF_LS) : Bool :=
  absF_allM fun c r => !absF_av bot top lo x hi c r ||
    ((bot || c != 2 || r == (x.2.2.1 + 1) % 3) && (c != 3 || r == (x.2.2.2 + 1) % 5))

def absF_T2 (bot top f : Bool) (lo x hi : absF_LS) : Bool :=
  absF_allM fun c r => !absF_av bot top lo x hi c r || absF_isE4 c r ||
    ((top || !absF_kB bot hi x) && (bot || absF_kB f x lo))

/-- Two distinct available moves in one layer: different components, one is `E⁴`, not with `D⁰`,
and they commute. -/
def absF_L6 (bot top _f : Bool) (lo x hi : absF_LS) : Bool :=
  absF_allM fun c r => absF_allM fun c' r' =>
    !absF_av bot top lo x hi c r || !absF_av bot top lo x hi c' r' || (c == c' && r == r') ||
    (c != c' && (absF_isE4 c r || absF_isE4 c' r') &&
      !(absF_isE4 c r && c' == 2 && r' == 0) && !(absF_isE4 c' r' && c == 2 && r == 0) &&
      absF_av bot top lo (absF_setc x c r) hi c' r')

set_option maxRecDepth 100000 in
theorem absF_chkL2 : absF_forW3 absF_L2 = true := by decide

set_option maxRecDepth 100000 in
theorem absF_chkT2 : absF_forW3 absF_T2 = true := by decide

set_option maxRecDepth 100000 in
theorem absF_chkL6 : absF_forW3 absF_L6 = true := by decide

/-- Token consistency across consecutive cuts. -/
def absF_forT1 : Bool :=
  absF_pairT.all fun t => t.1 || absF_pairT.all fun u =>
    u.2.1 != t.2.2 || !absF_kB false t.2.1 t.2.2 || absF_kB u.1 u.2.1 u.2.2

set_option maxRecDepth 100000 in
theorem absF_chkT1 : absF_forT1 = true := by decide

def absF_los (g : Bool) (x : absF_LS) : List (Bool × Bool × absF_LS) :=
  if g then [(true, false, absF_Z)]
  else absF_pairT.filterMap fun u => if u.2.1 == x then some (false, u.1, u.2.2) else none

def absF_his (hi : absF_LS) : List (Bool × absF_LS) :=
  (if absF_tB false hi then [(true, absF_Z)] else []) ++
    absF_pairT.filterMap fun u => if !u.1 && u.2.2 == hi then some (false, u.2.1) else none

/-- All windows of two adjacent layers `x` (lower) and `hi` (upper). -/
def absF_forW4 (P : Bool → Bool → absF_LS → absF_LS → absF_LS → Bool → absF_LS → Bool) : Bool :=
  absF_pairT.all fun t => (absF_los t.1 t.2.2).all fun q => (absF_his t.2.1).all fun h =>
    P q.1 q.2.1 q.2.2 t.2.2 t.2.1 h.1 h.2

/-- The available moves of a window. -/
def absF_mv (bot top : Bool) (lo x hi : absF_LS) : List (ℕ × ℕ) :=
  ((List.range 4).flatMap fun c => (List.range 5).map fun r => (c, r)).filter
    fun m => absF_av bot top lo x hi m.1 m.2

/-- Moves in adjacent layers commute. -/
def absF_W4 (bot _f : Bool) (lo x hi : absF_LS) (tophi : Bool) (hh : absF_LS) : Bool :=
  (absF_mv bot false lo x hi).all fun m => (absF_mv false tophi x hi hh).all fun m' =>
    absF_av false tophi (absF_setc x m.1 m.2) hi hh m'.1 m'.2 &&
      absF_av bot false lo x (absF_setc hi m'.1 m'.2) m.1 m.2

set_option maxRecDepth 100000 in
theorem absF_chkW4 : absF_forW4 absF_W4 = true := by decide


/-! ## A general labelled diamond lemma -/

def absF_labs {S L : Type} (lab : S → S → L) (f : ℕ → S) (m : ℕ) : List L :=
  (List.range m).map fun j => lab (f j) (f (j + 1))

theorem absF_labs_succ {S L : Type} (lab : S → S → L) (f : ℕ → S) (m : ℕ) :
    absF_labs lab f (m + 1) = lab (f 0) (f 1) :: absF_labs lab (fun j => f (j + 1)) m := by
  unfold absF_labs
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem absF_exists_max {S : Type} (R : S → S → Prop) (Good : S → Prop) (μ : S → ℕ)
    (hμ : ∀ s a, Good s → R s a → μ a < μ s) (hgood : ∀ s a, Good s → R s a → Good a) :
    ∀ s, Good s → ∃ (m : ℕ) (g : ℕ → S), g 0 = s ∧ (∀ j < m, R (g j) (g (j + 1))) ∧
      ∀ a, ¬ R (g m) a := by
  intro s
  induction hk : μ s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    intro hs
    by_cases h : ∃ a, R s a
    · obtain ⟨a, ha⟩ := h
      obtain ⟨m, g, hg0, hgs, hgm⟩ := ih (μ a) (hk ▸ hμ s a hs ha) a rfl (hgood s a hs ha)
      refine ⟨m + 1, fun j => if j = 0 then s else g (j - 1), by simp, ?_, ?_⟩
      · intro j hj
        rcases j with _ | j
        · simpa [hg0] using ha
        · simpa using hgs j (by omega)
      · simpa using hgm
    · push Not at h
      exact ⟨0, fun _ => s, rfl, by simp, by simpa using h⟩

theorem absF_filter_swap {L : Type} (p : L → Bool) (x y : L) (t : List L)
    (h : p x = false ∨ p y = false) : (x :: y :: t).filter p = (y :: x :: t).filter p := by
  rcases h with h | h <;> cases hx : p x <;> cases hy : p y <;> simp_all [List.filter_cons]

theorem absF_gen {S L : Type} (R : S → S → Prop) (lab : S → S → L) (Good : S → Prop)
    (μ : S → ℕ) (hμ : ∀ s a, Good s → R s a → μ a < μ s)
    (hgood : ∀ s a, Good s → R s a → Good a) (p : L → Bool)
    (hdiam : ∀ s a b, Good s → R s a → R s b → a ≠ b → ∃ c, R a c ∧ R b c ∧
      lab a c = lab s b ∧ lab b c = lab s a ∧ (p (lab s a) = false ∨ p (lab s b) = false)) :
    ∀ s, Good s → ∀ (f g : ℕ → S) (ℓ m : ℕ), f 0 = s → g 0 = s →
      (∀ j < ℓ, R (f j) (f (j + 1))) → (∀ j < m, R (g j) (g (j + 1))) →
      (∀ a, ¬ R (f ℓ) a) → (∀ a, ¬ R (g m) a) →
      ℓ = m ∧ (absF_labs lab f ℓ).filter p = (absF_labs lab g m).filter p := by
  intro s
  induction hk : μ s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    intro hs f g ℓ m hf0 hg0 hf hg hfm hgm
    rcases ℓ with _ | ℓ <;> rcases m with _ | m
    · simp [absF_labs]
    · exact absurd (hg 0 (by omega)) (by simpa [hg0, hf0] using hfm (g 1))
    · exact absurd (hf 0 (by omega)) (by simpa [hg0, hf0] using hgm (f 1))
    · have ha : R s (f 1) := by simpa [hf0] using hf 0 (by omega)
      have hb : R s (g 1) := by simpa [hg0] using hg 0 (by omega)
      have hfs : ∀ j < ℓ, R (f (j + 1)) (f (j + 1 + 1)) := fun j hj => hf (j + 1) (by omega)
      have hgs : ∀ j < m, R (g (j + 1)) (g (j + 1 + 1)) := fun j hj => hg (j + 1) (by omega)
      rw [absF_labs_succ, absF_labs_succ, hf0, hg0]
      by_cases hab : f 1 = g 1
      · obtain ⟨h1, h2⟩ := ih (μ (f 1)) (hk ▸ hμ s _ hs ha) (f 1) rfl (hgood s _ hs ha)
          (fun j => f (j + 1)) (fun j => g (j + 1)) ℓ m rfl hab.symm hfs hgs hfm hgm
        subst h1
        rw [hab]
        simp [List.filter_cons, h2]
      · obtain ⟨c, hac, hbc, hl1, hl2, hp⟩ := hdiam s (f 1) (g 1) hs ha hb hab
        have hGa := hgood s _ hs ha
        have hGb := hgood s _ hs hb
        obtain ⟨m', h, h0, hh, hhm⟩ := absF_exists_max R Good μ hμ hgood c (hgood _ _ hGa hac)
        have key : ∀ (x : S), R x c → Good x → μ x < k → ∀ (f' : ℕ → S) (ℓ' : ℕ), f' 0 = x →
            (∀ j < ℓ', R (f' j) (f' (j + 1))) → (∀ a, ¬ R (f' ℓ') a) →
            ℓ' = m' + 1 ∧ (absF_labs lab f' ℓ').filter p = (lab x c :: absF_labs lab h m').filter p := by
          intro x hxc hGx hμx f' ℓ' hf'0 hf' hf'm
          have := ih (μ x) hμx x rfl hGx f' (fun j => if j = 0 then x else h (j - 1)) ℓ' (m' + 1)
            hf'0 (by simp) hf' (by
              intro j hj
              rcases j with _ | j
              · simpa [h0] using hxc
              · simpa using hh j (by omega)) hf'm (by simpa using hhm)
          refine ⟨this.1, ?_⟩
          rw [this.2, absF_labs_succ]
          simp [h0]
        obtain ⟨e1, e2⟩ := key (f 1) hac hGa (hk ▸ hμ s _ hs ha) (fun j => f (j + 1)) ℓ rfl hfs hfm
        obtain ⟨e3, e4⟩ := key (g 1) hbc hGb (hk ▸ hμ s _ hs hb) (fun j => g (j + 1)) m rfl hgs hgm
        refine ⟨by omega, ?_⟩
        have q1 : (lab s (f 1) :: absF_labs lab (fun j => f (j + 1)) ℓ).filter p =
            (lab s (f 1) :: lab s (g 1) :: absF_labs lab h m').filter p := by
          rw [List.filter_cons, e2, List.filter_cons (x := lab (f 1) c), hl1]
          simp [List.filter_cons]
        have q2 : (lab s (g 1) :: absF_labs lab (fun j => g (j + 1)) m).filter p =
            (lab s (g 1) :: lab s (f 1) :: absF_labs lab h m').filter p := by
          rw [List.filter_cons, e4, List.filter_cons (x := lab (g 1) c), hl2]
          simp [List.filter_cons]
        rw [q1, q2]
        exact absF_filter_swap p _ _ _ hp

/-! ## Global layer view -/

def absF_lay (s : Var → ℕ) (j : ℕ) : absF_LS :=
  if j = 0 then (s (.A 0), s (.B 0), s .C0, 0) else (s (.A j), s (.B j), s (.D j), s (.E j))

def absF_jv : Var → ℕ
  | .A i => i
  | .B i => i
  | .C0 => 0
  | .D i => i
  | .E i => i

def absF_cv : Var → ℕ
  | .A _ => 0
  | .B _ => 1
  | .C0 => 2
  | .D _ => 2
  | .E _ => 3

def absF_lo (s : Var → ℕ) (j : ℕ) : absF_LS := if j = 0 then absF_Z else absF_lay s (j - 1)
def absF_hi (n : ℕ) (s : Var → ℕ) (j : ℕ) : absF_LS :=
  if j + 1 = n then absF_Z else absF_lay s (j + 1)

/-- The local invariant. -/
def absF_Inv (n : ℕ) (s : Var → ℕ) : Prop :=
  (∀ k, k + 1 < n → absF_pB (decide (k = 0)) (absF_lay s (k + 1)) (absF_lay s k) = true) ∧
    absF_tB (decide (n = 1)) (absF_lay s (n - 1)) = true

@[simp] theorem absF_lay_A (s : Var → ℕ) (k : ℕ) : (absF_lay s k).1 = s (.A k) := by
  unfold absF_lay; split_ifs <;> simp_all
@[simp] theorem absF_lay_B (s : Var → ℕ) (k : ℕ) : (absF_lay s k).2.1 = s (.B k) := by
  unfold absF_lay; split_ifs <;> simp_all
theorem absF_lay_D (s : Var → ℕ) {k : ℕ} (hk : k ≠ 0) : (absF_lay s k).2.2.1 = s (.D k) := by
  simp [absF_lay, hk]
theorem absF_lay_E (s : Var → ℕ) {k : ℕ} (hk : k ≠ 0) : (absF_lay s k).2.2.2 = s (.E k) := by
  simp [absF_lay, hk]
theorem absF_lay_C (s : Var → ℕ) : (absF_lay s 0).2.2.1 = s .C0 := by simp [absF_lay]

/-- Variables relevant for layers: `D₀`, `E₀` are excluded. -/
def absF_Ok (v : Var) : Prop := (∀ i, v = .D i → 1 ≤ i) ∧ (∀ i, v = .E i → 1 ≤ i)

theorem absF_Ok_of_exists {n : ℕ} {v : Var} (h : v.Exists n) : absF_Ok v := by
  cases v <;> simp_all [absF_Ok, Var.Exists]

theorem absF_lay_update (s : Var → ℕ) (v : Var) (r : ℕ) (hv : absF_Ok v) (k : ℕ) :
    absF_lay (Function.update s v r) k =
      if k = absF_jv v then absF_setc (absF_lay s k) (absF_cv v) r else absF_lay s k := by
  rcases hv with ⟨hD, hE⟩
  cases v with
  | A i =>
    clear hD hE
    by_cases hk : k = i
    · subst hk; by_cases h0 : k = 0
      · subst h0; simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply]
      · simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply, h0]
    · by_cases h0 : k = 0
      · subst h0; simp [absF_lay, absF_jv, Function.update_apply, hk, Ne.symm hk]
      · simp [absF_lay, absF_jv, Function.update_apply, h0, hk, Ne.symm hk]
  | B i =>
    clear hD hE
    by_cases hk : k = i
    · subst hk; by_cases h0 : k = 0
      · subst h0; simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply]
      · simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply, h0]
    · by_cases h0 : k = 0
      · subst h0; simp [absF_lay, absF_jv, Function.update_apply, hk, Ne.symm hk]
      · simp [absF_lay, absF_jv, Function.update_apply, h0, hk, Ne.symm hk]
  | C0 =>
    clear hD hE
    by_cases hk : k = 0
    · subst hk; simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply]
    · simp [absF_lay, absF_jv, hk, Function.update_apply]
  | D i =>
    have hi := hD i rfl
    clear hD hE
    by_cases hk : k = i
    · subst hk
      have h0 : k ≠ 0 := by omega
      simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply, h0]
    · by_cases h0 : k = 0
      · subst h0; simp [absF_lay, absF_jv, Function.update_apply, hk]
      · simp [absF_lay, absF_jv, Function.update_apply, h0, hk, Ne.symm hk]
  | E i =>
    have hi := hE i rfl
    clear hD hE
    by_cases hk : k = i
    · subst hk
      have h0 : k ≠ 0 := by omega
      simp [absF_lay, absF_jv, absF_cv, absF_setc, Function.update_apply, h0]
    · by_cases h0 : k = 0
      · subst h0; simp [absF_lay, absF_jv, Function.update_apply, hk]
      · simp [absF_lay, absF_jv, Function.update_apply, h0, hk, Ne.symm hk]

theorem absF_valid_iff (n : ℕ) (s : Var → ℕ) :
    ValidStates n s ↔ ∀ i, 1 ≤ i → i < n → absF_VL (absF_lay s (i - 1)).2.1 (absF_lay s i) = true := by
  unfold ValidStates
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hin => ?_
  have hi0 : i ≠ 0 := by omega
  simp only [absF_VL, decide_eq_true_eq, absF_VLP, absF_lay_B, absF_lay_A, absF_lay_D s hi0,
    absF_lay_E s hi0]


/-! ## Bridge between `AStep` and local availability -/

theorem absF_astep_update_iff (n : ℕ) (s : Var → ℕ) (v : Var) (r : ℕ) :
    AStep n s (Function.update s v r) ↔ IsAssignment n (Function.update s v r) ∧
      ValidStates n (Function.update s v r) ∧ s v ≠ r ∧
      ¬ (∃ i, v = .E i ∧ (s v, r) ∈ exceptionPairs) ∧ Table5 n s v (s v) r := by
  unfold AStep
  constructor
  · rintro ⟨h1, h2, w, -, hne, hex, ht⟩
    have hwv : w = v := by
      by_contra hwv
      simp [Function.update_of_ne hwv] at hne
    subst hwv
    simp only [Function.update_self] at hne hex ht
    exact ⟨h1, h2, hne, hex, ht⟩
  · rintro ⟨h1, h2, hne, hex, ht⟩
    refine ⟨h1, h2, v, fun w hw => Function.update_of_ne hw _ _, ?_, ?_, ?_⟩
    · simpa using hne
    · simpa using hex
    · simpa using ht

theorem absF_assign_update {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) {v : Var}
    (hex : v.Exists n) (r : ℕ) :
    IsAssignment n (Function.update s v r) ↔ r < v.numValues := by
  constructor
  · intro h; simpa using (h v).1 hex
  · intro hr w
    by_cases hw : w = v
    · subst hw; simp [hr, hex]
    · simp only [Function.update_of_ne hw]; exact hs w

theorem absF_jv_lt {n : ℕ} (hn : 1 ≤ n) {v : Var} (hex : v.Exists n) : absF_jv v < n := by
  cases v <;> simp_all [Var.Exists, absF_jv] <;> omega

theorem absF_valid_update {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hvs : ValidStates n s) {v : Var}
    (hex : v.Exists n) (r : ℕ) :
    ValidStates n (Function.update s v r) ↔
      (absF_jv v ≠ 0 → absF_VL (absF_lay s (absF_jv v - 1)).2.1
        (absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r) = true) ∧
      (absF_jv v + 1 < n → absF_VL (absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r).2.1
        (absF_lay s (absF_jv v + 1)) = true) := by
  have hok := absF_Ok_of_exists hex
  have hj := absF_jv_lt hn hex
  rw [absF_valid_iff] at hvs ⊢
  simp only [absF_lay_update s v r hok]
  set j := absF_jv v
  constructor
  · intro h
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · have := h j (by omega) hj
      rwa [if_neg (show j - 1 ≠ j by omega), if_pos rfl] at this
    · have := h (j + 1) (by omega) h1
      simp only [Nat.add_sub_cancel, if_true, show j + 1 ≠ j by omega, if_false] at this
      exact this
  · rintro ⟨h0, h1⟩ i hi hin
    by_cases hij : i = j
    · rw [if_neg (show i - 1 ≠ j by omega), if_pos hij, hij]
      exact h0 (by omega)
    · by_cases hij' : i - 1 = j
      · have e : i = j + 1 := by omega
        rw [if_pos hij', if_neg hij, hij', e]
        exact h1 (by omega)
      · rw [if_neg hij, if_neg hij']
        exact hvs i hi hin

theorem absF_p120_iff {r r' : ℕ} (h : r < 5) (h' : r' < 5) :
    Precedes [1, 2, 0] r r' ↔ absF_p120.contains (r, r') = true := by
  unfold Precedes; interval_cases r <;> interval_cases r' <;> decide
theorem absF_p13402_iff {r r' : ℕ} (h : r < 5) (h' : r' < 5) :
    Precedes [1, 3, 4, 0, 2] r r' ↔ absF_p13402.contains (r, r') = true := by
  unfold Precedes; interval_cases r <;> interval_cases r' <;> decide
theorem absF_p01234_iff {r r' : ℕ} (h : r < 5) (h' : r' < 5) :
    Precedes [0, 1, 2, 3, 4] r r' ↔ absF_p01234.contains (r, r') = true := by
  unfold Precedes; interval_cases r <;> interval_cases r' <;> decide

theorem absF_t5_iff {n : ℕ} (s : Var → ℕ) {v : Var} (hex : v.Exists n) {r : ℕ}
    (hr : r < v.numValues) (hs : s v < v.numValues) :
    Table5 n s v (s v) r ↔
      absF_t5 (decide (absF_jv v = 0)) (decide (absF_jv v + 1 = n)) (absF_lo s (absF_jv v))
        (absF_lay s (absF_jv v)) (absF_hi n s (absF_jv v)) (absF_cv v) r = true := by
  cases v with
  | A i =>
    simp only [Var.Exists] at hex
    simp only [Var.numValues] at hr hs
    by_cases h : i + 1 = n
    · simp [Table5, absF_t5, absF_jv, absF_cv, absF_hi, h]; omega
    · have h1 : i + 1 ≠ 0 := by omega
      simp [Table5, absF_t5, absF_jv, absF_cv, absF_hi, h, absF_lay_D s h1]
      constructor
      · rintro (⟨h2, -⟩ | h2 | h2) <;> first | omega | tauto
      · intro h2; right; omega
  | B i =>
    simp only [Var.Exists] at hex
    simp only [Var.numValues] at hr hs
    by_cases h : i = 0
    · subst h; simp [Table5, absF_t5, absF_jv, absF_cv, absF_lay_C, and_assoc]
    · simp [Table5, absF_t5, absF_jv, absF_cv, h, absF_lay_E s h]
      omega
  | C0 =>
    simp only [Var.numValues] at hr hs
    simp [Table5, absF_t5, absF_jv, absF_cv, absF_lay_C, and_assoc]
  | D i =>
    simp only [Var.Exists] at hex
    simp only [Var.numValues] at hr hs
    have h : i ≠ 0 := by omega
    simp only [Table5, absF_t5, absF_jv, absF_cv, h, decide_false, absF_lay_D s h, absF_lay_A,
      Bool.false_eq_true, ↓reduceIte, absF_p120_iff (r := s (.D i)) (r' := r) (by omega) (by omega)]
    simp [and_assoc]
  | E i =>
    simp only [Var.Exists] at hex
    simp only [Var.numValues] at hr hs
    have h : i ≠ 0 := by omega
    simp only [Table5, absF_t5, absF_jv, absF_cv, h, decide_false, absF_lay_E s h, absF_lay_B,
      Bool.false_eq_true, ↓reduceIte, absF_lo, absF_p120_iff (r := s (.E i)) hs hr,
      absF_p13402_iff hs hr, absF_p01234_iff hs hr]
    simp [and_assoc, or_assoc]


theorem absF_comp_lay (s : Var → ℕ) {v : Var} (hok : absF_Ok v) :
    absF_comp (absF_lay s (absF_jv v)) (absF_cv v) = s v := by
  rcases hok with ⟨hD, hE⟩
  cases v with
  | A i => simp [absF_comp, absF_cv, absF_jv]
  | B i => simp [absF_comp, absF_cv, absF_jv]
  | C0 => simp [absF_comp, absF_cv, absF_jv, absF_lay]
  | D i => have := hD i rfl; simp only [absF_comp, absF_cv, absF_jv]; exact absF_lay_D s (by omega)
  | E i => have := hE i rfl; simp only [absF_comp, absF_cv, absF_jv]; exact absF_lay_E s (by omega)

theorem absF_nv_eq {n : ℕ} {v : Var} (hex : v.Exists n) :
    absF_nv (decide (absF_jv v = 0)) (absF_cv v) = v.numValues := by
  cases v with
  | D i => simp only [Var.Exists] at hex; simp [absF_nv, absF_cv, absF_jv, Var.numValues, show i ≠ 0 by omega]
  | E i => simp only [Var.Exists] at hex; simp [absF_nv, absF_cv, absF_jv, Var.numValues, show i ≠ 0 by omega]
  | _ => simp [absF_nv, absF_cv, absF_jv, Var.numValues]

theorem absF_exc_iff (s : Var → ℕ) {v : Var} (hok : absF_Ok v) (r : ℕ) :
    (∃ i, v = .E i ∧ (s v, r) ∈ exceptionPairs) ↔
      (absF_cv v == 3 && absF_excB (absF_comp (absF_lay s (absF_jv v)) 3) r) = true := by
  have h := absF_comp_lay s hok
  cases v with
  | E i =>
    simp only [absF_cv] at h
    simp [absF_cv, h, absF_excB, exceptionPairs]
  | _ => simp [absF_cv]

theorem absF_bridge {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hs : IsAssignment n s)
    (hvs : ValidStates n s) {v : Var} (hex : v.Exists n) (r : ℕ) :
    AStep n s (Function.update s v r) ↔
      absF_av (decide (absF_jv v = 0)) (decide (absF_jv v + 1 = n)) (absF_lo s (absF_jv v))
        (absF_lay s (absF_jv v)) (absF_hi n s (absF_jv v)) (absF_cv v) r = true := by
  have hok := absF_Ok_of_exists hex
  have hj := absF_jv_lt hn hex
  have hsv : s v < v.numValues := (hs v).1 hex
  rw [absF_astep_update_iff, absF_assign_update hs hex, absF_valid_update hn hvs hex,
    absF_exc_iff s hok r]
  by_cases hr : r < v.numValues
  · rw [absF_t5_iff s hex hr hsv]
    have hc := absF_comp_lay s hok
    have hnv := absF_nv_eq hex
    have hjn : absF_jv v + 1 < n ↔ ¬ (absF_jv v + 1 = n) := by omega
    rw [hjn]
    unfold absF_av
    rw [hc, hnv]
    by_cases h0 : absF_jv v = 0 <;> by_cases h1 : absF_jv v + 1 = n <;>
      simp [absF_lo, absF_hi, h0, h1, hr, eq_comm (a := r)] <;> (try split_ifs) <;> tauto
  · have hnv := absF_nv_eq hex
    simp [absF_av, hnv, hr]


/-! ## Applying the window checks to invariant states -/

theorem absF_pB_iff (f : Bool) (u l : absF_LS) : absF_pB f u l = true ↔ (f, u, l) ∈ absF_pairT := by
  simp [absF_pB]
theorem absF_tB_iff (f : Bool) (x : absF_LS) : absF_tB f x = true ↔ (f, x) ∈ absF_topT := by
  simp [absF_tB]

theorem absF_dec01 {j : ℕ} (hj : j ≠ 0) : decide (j - 1 = 0) = decide (j = 1) := by
  by_cases h : j = 1 <;> simp [h] <;> omega

theorem absF_W3_apply {P : Bool → Bool → Bool → absF_LS → absF_LS → absF_LS → Bool}
    (hP : absF_forW3 P = true) {n : ℕ} {s : Var → ℕ} (hI : absF_Inv n s) {j : ℕ} (hj : j < n) :
    P (decide (j = 0)) (decide (j + 1 = n)) (decide (j = 1)) (absF_lo s j) (absF_lay s j)
      (absF_hi n s j) = true := by
  unfold absF_forW3 at hP
  simp only [Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP
  obtain ⟨hI1, hI2⟩ := hI
  by_cases h0 : j = 0
  · subst h0
    by_cases hn1 : n = 1
    · subst hn1
      have := h1 _ ((absF_tB_iff _ _).1 hI2)
      simpa [absF_lo, absF_hi] using this
    · have := h2 _ ((absF_pB_iff _ _ _).1 (hI1 0 (by omega)))
      simpa [absF_lo, absF_hi, show ¬ 1 = n by omega] using this
  · have hm := hI1 (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega, absF_dec01 h0] at hm
    have h3' := h3 _ ((absF_pB_iff _ _ _).1 hm)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h3'
    by_cases ht : j + 1 = n
    · have htop : absF_tB false (absF_lay s j) = true := by
        rw [show j = n - 1 by omega]; simpa [show n ≠ 1 by omega] using hI2
      rcases h3'.1 with h | h
      · simp [htop] at h
      · simpa [h0, ht, absF_lo, absF_hi] using h
    · have hm2 := hI1 j (by omega)
      simp only [h0, decide_false] at hm2
      rcases h3'.2 _ ((absF_pB_iff _ _ _).1 hm2) with (h | h) | h
      · simp at h
      · simp at h
      · simpa [h0, ht, absF_lo, absF_hi] using h

theorem absF_W4_apply {P : Bool → Bool → absF_LS → absF_LS → absF_LS → Bool → absF_LS → Bool}
    (hP : absF_forW4 P = true) {n : ℕ} {s : Var → ℕ} (hI : absF_Inv n s) {j : ℕ}
    (hj : j + 1 < n) :
    P (decide (j = 0)) (decide (j = 1)) (absF_lo s j) (absF_lay s j) (absF_lay s (j + 1))
      (decide (j + 2 = n)) (absF_hi n s (j + 1)) = true := by
  unfold absF_forW4 at hP
  simp only [List.all_eq_true] at hP
  obtain ⟨hI1, hI2⟩ := hI
  have ht := hP _ ((absF_pB_iff _ _ _).1 (hI1 j hj))
  have hq : (decide (j = 0), decide (j = 1), absF_lo s j) ∈ absF_los (decide (j = 0)) (absF_lay s j) := by
    by_cases h0 : j = 0
    · subst h0; simp [absF_los, absF_lo]
    · have hm := hI1 (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega, absF_dec01 h0] at hm
      simp only [absF_los, h0, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
      exact ⟨_, (absF_pB_iff _ _ _).1 hm, by simp [absF_lo, h0]⟩
  have hh : (decide (j + 2 = n), absF_hi n s (j + 1)) ∈ absF_his (absF_lay s (j + 1)) := by
    by_cases h2 : j + 2 = n
    · have htop : absF_tB false (absF_lay s (j + 1)) = true := by
        rw [show j + 1 = n - 1 by omega]; simpa [show n ≠ 1 by omega] using hI2
      simp [absF_his, htop, h2, absF_hi]
    · have hm := hI1 (j + 1) (by omega)
      simp only [show j + 1 ≠ 0 by omega, decide_false] at hm
      simp only [absF_his, List.mem_append, List.mem_filterMap]
      right
      exact ⟨_, (absF_pB_iff _ _ _).1 hm, by simp [absF_hi, h2, show j + 1 + 1 ≠ n by omega]⟩
  exact ht _ hq _ hh

theorem absF_T1_apply {n : ℕ} {s : Var → ℕ} (hI : absF_Inv n s) {k : ℕ} (hk : k + 2 < n)
    (h : absF_kB false (absF_lay s (k + 2)) (absF_lay s (k + 1)) = true) :
    absF_kB (decide (k = 0)) (absF_lay s (k + 1)) (absF_lay s k) = true := by
  have hP := absF_chkT1
  unfold absF_forT1 at hP
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hP
  have h1 := hI.1 (k + 1) (by omega)
  simp only [show k + 1 ≠ 0 by omega, decide_false] at h1
  have h2 := hI.1 k (by omega)
  rcases hP _ ((absF_pB_iff _ _ _).1 h1) with h3 | h3
  · simp at h3
  · rcases h3 _ ((absF_pB_iff _ _ _).1 h2) with (h4 | h4) | h4
    · simp at h4
    · simp [h] at h4
    · exact h4

theorem absF_allM_spec {q : ℕ → ℕ → Bool} (h : absF_allM q = true) {c r : ℕ} (hc : c < 4)
    (hr : r < 5) : q c r = true := by
  unfold absF_allM at h
  simp only [List.all_eq_true, List.mem_range] at h
  exact h c hc r hr

theorem absF_mem_mv {bot top : Bool} {lo x hi : absF_LS} {c r : ℕ} (hc : c < 4) (hr : r < 5)
    (h : absF_av bot top lo x hi c r = true) : (c, r) ∈ absF_mv bot top lo x hi := by
  simp only [absF_mv, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨⟨c, hc, r, hr, rfl⟩, h⟩

theorem absF_av_r {bot top : Bool} {lo x hi : absF_LS} {c r : ℕ}
    (h : absF_av bot top lo x hi c r = true) : r < 5 := by
  unfold absF_av at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1.1.1.2
  unfold absF_nv at this; split at this <;> (try split_ifs at this) <;> omega

theorem absF_cv_lt (v : Var) : absF_cv v < 4 := by cases v <;> simp [absF_cv]


/-! ## Steps, windows after an update -/

theorem absF_step_form {n : ℕ} {s s' : Var → ℕ} (hs : IsAssignment n s) (h : AStep n s s') :
    ∃ v, v.Exists n ∧ s' = Function.update s v (s' v) ∧ s v ≠ s' v := by
  obtain ⟨h1, -, v, hw, hne, -, -⟩ := h
  refine ⟨v, ?_, ?_, hne⟩
  · by_contra hex
    exact hne (by rw [(hs v).2 hex, (h1 v).2 hex])
  · funext w
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [Function.update_of_ne hwv]; exact hw w hwv

/-- Local availability of the change of `v` to `r` in the state `s`. -/
def absF_AV (n : ℕ) (s : Var → ℕ) (v : Var) (r : ℕ) : Bool :=
  absF_av (decide (absF_jv v = 0)) (decide (absF_jv v + 1 = n)) (absF_lo s (absF_jv v))
    (absF_lay s (absF_jv v)) (absF_hi n s (absF_jv v)) (absF_cv v) r

theorem absF_lo_update (s : Var → ℕ) {v : Var} (hok : absF_Ok v) (r j : ℕ) :
    absF_lo (Function.update s v r) j =
      if j ≠ 0 ∧ j = absF_jv v + 1 then absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r
      else absF_lo s j := by
  unfold absF_lo
  rw [absF_lay_update s v r hok]
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases h1 : j = absF_jv v + 1
    · rw [if_neg h0, if_pos (show j - 1 = absF_jv v by omega), if_pos ⟨h0, h1⟩,
        show j - 1 = absF_jv v by omega]
    · rw [if_neg h0, if_neg (show ¬ (j - 1 = absF_jv v) by omega), if_neg (fun h => h1 h.2),
        if_neg h0]

theorem absF_hi_update (n : ℕ) (s : Var → ℕ) {v : Var} (hok : absF_Ok v) (r j : ℕ) :
    absF_hi n (Function.update s v r) j =
      if j + 1 ≠ n ∧ j + 1 = absF_jv v then absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r
      else absF_hi n s j := by
  unfold absF_hi
  rw [absF_lay_update s v r hok]
  by_cases h0 : j + 1 = n
  · simp [h0]
  · by_cases h1 : j + 1 = absF_jv v
    · rw [if_neg h0, if_pos h1, if_pos ⟨h0, h1⟩, h1]
    · rw [if_neg h0, if_neg h1, if_neg (fun h => h1 h.2), if_neg h0]

theorem absF_AV_update (n : ℕ) (s : Var → ℕ) {v w : Var} (hok : absF_Ok v) (r r' : ℕ) :
    absF_AV n (Function.update s v r) w r' =
      absF_av (decide (absF_jv w = 0)) (decide (absF_jv w + 1 = n))
        (if absF_jv w ≠ 0 ∧ absF_jv w = absF_jv v + 1 then
          absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r else absF_lo s (absF_jv w))
        (if absF_jv w = absF_jv v then absF_setc (absF_lay s (absF_jv w)) (absF_cv v) r
          else absF_lay s (absF_jv w))
        (if absF_jv w + 1 ≠ n ∧ absF_jv w + 1 = absF_jv v then
          absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r else absF_hi n s (absF_jv w))
        (absF_cv w) r' := by
  unfold absF_AV
  rw [absF_lo_update s hok, absF_lay_update s v r hok, absF_hi_update n s hok]

/-! ## The invariant is preserved -/

theorem absF_inv_step {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hI : absF_Inv n s) {v : Var}
    (hex : v.Exists n) {r : ℕ} (hav : absF_AV n s v r = true) :
    absF_Inv n (Function.update s v r) := by
  have hok := absF_Ok_of_exists hex
  have hj := absF_jv_lt hn hex
  have hL := absF_W3_apply absF_chkL1 hI hj
  unfold absF_L1 at hL
  have hL' := absF_allM_spec hL (absF_cv_lt v) (absF_av_r hav)
  unfold absF_AV at hav
  simp only [hav, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hL'
  obtain ⟨hA, hB⟩ := hL'
  simp only [absF_Inv, absF_lay_update s v r hok]
  generalize absF_jv v = j at hA hB hj
  constructor
  · intro k hk
    by_cases hk1 : k + 1 = j
    · rw [if_pos hk1, if_neg (by omega), hk1]
      have h0 : j ≠ 0 := by omega
      have e1 : decide (k = 0) = decide (j = 1) := by
        rw [decide_eq_decide]; constructor <;> intro <;> omega
      have e2 : absF_lo s j = absF_lay s k := by
        simp [absF_lo, h0, show j - 1 = k by omega]
      rw [e1, ← e2]
      simpa [h0] using hA
    · by_cases hk2 : k = j
      · subst hk2
        rw [if_neg (by omega), if_pos rfl]
        simpa [show ¬ k + 1 = n by omega, absF_hi] using hB
      · rw [if_neg hk1, if_neg hk2]
        exact hI.1 k hk
  · by_cases ht : n - 1 = j
    · rw [if_pos ht]
      have e1 : decide (n = 1) = decide (j = 0) := by
        rw [decide_eq_decide]; constructor <;> intro <;> omega
      rw [e1, ht]
      simpa [show j + 1 = n by omega] using hB
    · rw [if_neg ht]; exact hI.2

/-! ## Labels -/

def absF_lbl : Var → ℕ → Label
  | .A i, _ => .A i
  | .B i, _ => .B i
  | .C0, _ => .C0
  | .D i, r => .D i r
  | .E i, r => .E i r

theorem absF_lbl_var (v : Var) (r : ℕ) : (absF_lbl v r).var = v := by cases v <;> rfl

open Classical in
/-- The label of a single change (junk if `s = s'`). -/
noncomputable def absF_lab (s s' : Var → ℕ) : Label :=
  if h : ∃ v, s v ≠ s' v then absF_lbl h.choose (s' h.choose) else .C0

theorem absF_lab_update (s : Var → ℕ) (v : Var) (r : ℕ) (h : s v ≠ r) :
    absF_lab s (Function.update s v r) = absF_lbl v r := by
  have hex : ∃ w, s w ≠ Function.update s v r w := ⟨v, by simpa using h⟩
  have hc : hex.choose = v := by
    by_contra hne
    exact hex.choose_spec (by rw [Function.update_of_ne hne])
  unfold absF_lab
  rw [dif_pos hex, hc]
  simp

theorem absF_AV_ne {n : ℕ} {s : Var → ℕ} {v : Var} (hok : absF_Ok v) {r : ℕ}
    (h : absF_AV n s v r = true) : s v ≠ r := by
  unfold absF_AV absF_av at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rw [← absF_comp_lay s hok]
  exact fun e => h.1.1.1.1.1 e.symm

def absF_Good (n : ℕ) (s : Var → ℕ) : Prop := IsAssignment n s ∧ ValidStates n s ∧ absF_Inv n s

theorem absF_lreal {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) {v : Var}
    (hex : v.Exists n) {r : ℕ} (hav : absF_AV n s v r = true) :
    LRealizes s (Function.update s v r) (absF_lbl v r) := by
  have hok := absF_Ok_of_exists hex
  have hne := absF_AV_ne hok hav
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [absF_lbl_var] at hw; exact Function.update_of_ne hw _ _
  · rw [absF_lbl_var]
    have hL := absF_W3_apply absF_chkL2 hG.2.2 (absF_jv_lt hn hex)
    unfold absF_L2 at hL
    have hL' := absF_allM_spec hL (absF_cv_lt v) (absF_av_r hav)
    unfold absF_AV at hav
    simp only [hav, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hL'
    have hsv : s v < v.numValues := (hG.1 v).1 hex
    rcases hok with ⟨hD, hE⟩
    cases v with
    | A i => simpa [absF_lbl, Label.Changes] using hne
    | B i => simpa [absF_lbl, Label.Changes] using hne
    | C0 => simpa [absF_lbl, Label.Changes] using hne
    | D i =>
      have h1 := hD i rfl
      have h2 := hL'.1
      simp only [absF_jv, absF_cv, absF_lay_D s (show i ≠ 0 by omega)] at h2
      simp only [Var.numValues] at hsv
      simp only [absF_lbl, Label.Changes, Function.update_self]
      simp only [not_true_eq_false, or_false, false_or, and_true] at h2 ⊢
      omega
    | E i =>
      have h1 := hE i rfl
      have h2 := hL'.2
      simp only [absF_jv, absF_cv, absF_lay_E s (show i ≠ 0 by omega)] at h2
      simp only [Var.numValues] at hsv
      simp only [absF_lbl, Label.Changes, Function.update_self]
      simp only [not_true_eq_false, or_false, false_or, and_true] at h2 ⊢
      omega

theorem absF_lreal_unique {s : Var → ℕ} {v : Var} {r : ℕ} (hne : s v ≠ r) {l : Label}
    (h : LRealizes s (Function.update s v r) l) : l = absF_lbl v r := by
  obtain ⟨h1, h2⟩ := h
  have hv : l.var = v := by
    by_contra hc
    have := h1 v (Ne.symm hc)
    simp at this
    exact hne this.symm
  subst hv
  cases l <;> simp_all [absF_lbl, Label.var, Label.Changes]

theorem absF_ord_lbl (v : Var) (r : ℕ) :
    Label.isOrdinary (absF_lbl v r) = !absF_isE4 (absF_cv v) r := by
  cases v with
  | E i => rcases r with _ | _ | _ | _ | _ | r <;> simp [absF_lbl, Label.isOrdinary, absF_isE4, absF_cv]
  | _ => simp [absF_lbl, Label.isOrdinary, absF_isE4, absF_cv]

theorem absF_triple_lbl (v : Var) (r k : ℕ) (h : Label.isTriple k (absF_lbl v r) = true) :
    absF_jv v = k ∧ ((absF_cv v = 2 ∧ r = 0) ∨ absF_cv v = 3) := by
  cases v <;> simp_all [absF_lbl, Label.isTriple, absF_jv, absF_cv] <;> omega

theorem absF_inj {v w : Var} (hv : absF_Ok v) (hw : absF_Ok w) (hj : absF_jv v = absF_jv w)
    (hc : absF_cv v = absF_cv w) : v = w := by
  rcases hv with ⟨hv1, -⟩
  rcases hw with ⟨hw1, -⟩
  cases v <;> cases w <;> simp only [absF_jv, absF_cv] at hj hc <;> (try subst hj) <;>
    first | rfl | omega | (exfalso; have := hw1 _ rfl; omega) | (exfalso; have := hv1 _ rfl; omega)

/-! ## Commuting available moves -/

theorem absF_same {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) {v w : Var}
    (hv : v.Exists n) (hw : w.Exists n) {r r' : ℕ} (hav : absF_AV n s v r = true)
    (haw : absF_AV n s w r' = true) (hj : absF_jv w = absF_jv v) (hne : ¬ (v = w ∧ r = r')) :
    absF_cv v ≠ absF_cv w ∧ (absF_isE4 (absF_cv v) r = true ∨ absF_isE4 (absF_cv w) r' = true) ∧
      ¬ (absF_isE4 (absF_cv v) r = true ∧ absF_cv w = 2 ∧ r' = 0) ∧
      ¬ (absF_isE4 (absF_cv w) r' = true ∧ absF_cv v = 2 ∧ r = 0) ∧
      absF_AV n (Function.update s v r) w r' = true := by
  have hok := absF_Ok_of_exists hv
  have hokw := absF_Ok_of_exists hw
  have hL := absF_W3_apply absF_chkL6 hG.2.2 (absF_jv_lt hn hv)
  unfold absF_L6 at hL
  have h1 := absF_allM_spec (absF_allM_spec hL (absF_cv_lt v) (absF_av_r hav)) (absF_cv_lt w)
    (absF_av_r haw)
  have hAV : absF_AV n (Function.update s v r) w r' =
      absF_av (decide (absF_jv v = 0)) (decide (absF_jv v + 1 = n)) (absF_lo s (absF_jv v))
        (absF_setc (absF_lay s (absF_jv v)) (absF_cv v) r) (absF_hi n s (absF_jv v)) (absF_cv w) r' := by
    rw [absF_AV_update n s hok, if_neg (by omega), if_pos hj, if_neg (by omega), hj]
  rw [hAV]
  unfold absF_AV at hav haw
  rw [hj] at haw
  simp only [hav, haw, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h1
  rcases h1 with ⟨hc, hr⟩ | ⟨⟨⟨⟨hc, hE⟩, h2⟩, h3⟩, h4⟩
  · exact absurd ⟨absF_inj hok hokw hj.symm hc, hr⟩ hne
  · refine ⟨hc, hE, ?_, ?_, h4⟩
    · rintro ⟨a1, a2, a3⟩; simp [a1, a2, a3] at h2
    · rintro ⟨a1, a2, a3⟩; simp [a1, a2, a3] at h3

theorem absF_adj {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) {v w : Var}
    (hv : v.Exists n) (hw : w.Exists n) {r r' : ℕ} (hav : absF_AV n s v r = true)
    (haw : absF_AV n s w r' = true) (hj : absF_jv w = absF_jv v + 1) :
    absF_AV n (Function.update s v r) w r' = true ∧
      absF_AV n (Function.update s w r') v r = true := by
  have hok := absF_Ok_of_exists hv
  have hokw := absF_Ok_of_exists hw
  have hjw := absF_jv_lt hn hw
  have hW := absF_W4_apply absF_chkW4 hG.2.2 (j := absF_jv v) (by omega)
  unfold absF_W4 at hW
  simp only [List.all_eq_true] at hW
  have hm : (absF_cv v, r) ∈ absF_mv (decide (absF_jv v = 0)) false (absF_lo s (absF_jv v))
      (absF_lay s (absF_jv v)) (absF_lay s (absF_jv v + 1)) := by
    apply absF_mem_mv (absF_cv_lt v) (absF_av_r hav)
    unfold absF_AV at hav
    rwa [show decide (absF_jv v + 1 = n) = false by rw [decide_eq_false_iff_not]; omega,
      show absF_hi n s (absF_jv v) = absF_lay s (absF_jv v + 1) by
        rw [absF_hi, if_neg (by omega)]] at hav
  have hm' : (absF_cv w, r') ∈ absF_mv false (decide (absF_jv v + 2 = n)) (absF_lay s (absF_jv v))
      (absF_lay s (absF_jv v + 1)) (absF_hi n s (absF_jv v + 1)) := by
    apply absF_mem_mv (absF_cv_lt w) (absF_av_r haw)
    unfold absF_AV at haw
    rw [hj] at haw
    have e1 : decide (absF_jv v + 1 = 0) = false := by simp
    have e3 : absF_lo s (absF_jv v + 1) = absF_lay s (absF_jv v) := by simp [absF_lo]
    rw [e1, e3] at haw
    exact haw
  obtain ⟨h1, h2⟩ : _ ∧ _ := by simpa only [Bool.and_eq_true] using hW _ hm _ hm'
  constructor
  · rw [absF_AV_update n s hok, hj, if_pos ⟨by omega, rfl⟩, if_neg (by omega), if_neg (by omega),
      show decide (absF_jv v + 1 = 0) = false by simp]
    exact h1
  · rw [absF_AV_update n s hokw, if_neg (by omega), if_neg (by omega),
      if_pos ⟨by omega, by omega⟩, show decide (absF_jv v + 1 = n) = false by
        rw [decide_eq_false_iff_not]; omega, hj]
    exact h2

def absF_tokP (s : Var → ℕ) (k : ℕ) : Prop :=
  absF_kB (decide (k = 0)) (absF_lay s (k + 1)) (absF_lay s k) = true

theorem absF_tok_down {n : ℕ} {s : Var → ℕ} (hI : absF_Inv n s) (k : ℕ) :
    ∀ d, k + d + 1 < n → absF_tokP s (k + d) → absF_tokP s k := by
  intro d
  induction d with
  | zero => intro _ h; simpa using h
  | succ d ih =>
    intro hlt h
    apply ih (by omega)
    unfold absF_tokP at h ⊢
    have := absF_T1_apply hI (k := k + d) (by omega)
    rw [show k + (d + 1) + 1 = k + d + 2 by omega, show k + (d + 1) = k + d + 1 by omega] at h
    simp only [show k + d + 1 ≠ 0 by omega, decide_false] at h
    exact this h

theorem absF_tok {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) {v w : Var}
    (hv : v.Exists n) (hw : w.Exists n) {r r' : ℕ} (hav : absF_AV n s v r = true)
    (haw : absF_AV n s w r' = true) (hlt : absF_jv v < absF_jv w) :
    absF_isE4 (absF_cv v) r = true ∨ absF_isE4 (absF_cv w) r' = true := by
  have hjw := absF_jv_lt hn hw
  have hT := absF_W3_apply absF_chkT2 hG.2.2 (absF_jv_lt hn hv)
  have hT' := absF_W3_apply absF_chkT2 hG.2.2 hjw
  unfold absF_T2 at hT hT'
  have t1 := absF_allM_spec hT (absF_cv_lt v) (absF_av_r hav)
  have t2 := absF_allM_spec hT' (absF_cv_lt w) (absF_av_r haw)
  unfold absF_AV at hav haw
  cases h1 : absF_isE4 (absF_cv v) r
  · cases h2 : absF_isE4 (absF_cv w) r'
    · exfalso
      simp only [hav, haw, h1, h2, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at t1 t2
      generalize absF_jv v = j at t1 t2 hlt
      generalize absF_jv w = j' at t1 t2 hlt hjw
      have a1 : absF_kB (decide (j = 0)) (absF_lay s (j + 1)) (absF_lay s j) = false := by
        rcases t1.1 with h | h
        · omega
        · rwa [absF_hi, if_neg (by omega)] at h
      have a2 : absF_tokP s (j' - 1) := by
        rcases t2.2 with h | h
        · omega
        · unfold absF_tokP
          rw [show j' - 1 + 1 = j' by omega, absF_dec01 (by omega)]
          rwa [absF_lo, if_neg (by omega)] at h
      have a3 := absF_tok_down hG.2.2 j (j' - 1 - j) (by omega)
        (by rw [show j + (j' - 1 - j) = j' - 1 by omega]; exact a2)
      unfold absF_tokP at a3
      rw [a1] at a3
      exact absurd a3 (by simp)
    · right; rfl
  · left; rfl

theorem absF_move {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) {v w : Var}
    (hv : v.Exists n) (hw : w.Exists n) {r r' : ℕ} (hav : absF_AV n s v r = true)
    (haw : absF_AV n s w r' = true) (hne : ¬ (v = w ∧ r = r')) :
    v ≠ w ∧ absF_AV n (Function.update s v r) w r' = true ∧
      (absF_isE4 (absF_cv v) r = true ∨ absF_isE4 (absF_cv w) r' = true) ∧
      (absF_jv w = absF_jv v → absF_cv v ≠ absF_cv w ∧
        ¬ (absF_isE4 (absF_cv v) r = true ∧ absF_cv w = 2 ∧ r' = 0) ∧
        ¬ (absF_isE4 (absF_cv w) r' = true ∧ absF_cv v = 2 ∧ r = 0)) := by
  have hok := absF_Ok_of_exists hv
  by_cases hj : absF_jv w = absF_jv v
  · obtain ⟨hc, hE, h2, h3, h4⟩ := absF_same hn hG hv hw hav haw hj hne
    exact ⟨fun e => hc (by rw [e]), h4, hE, fun _ => ⟨hc, h2, h3⟩⟩
  · have hvw : v ≠ w := fun e => hj (by rw [e])
    refine ⟨hvw, ?_, ?_, fun h => absurd h hj⟩
    · by_cases h1 : absF_jv w = absF_jv v + 1
      · exact (absF_adj hn hG hv hw hav haw h1).1
      · by_cases h2 : absF_jv v = absF_jv w + 1
        · exact (absF_adj hn hG hw hv haw hav h2).2
        · rw [absF_AV_update n s hok, if_neg (by omega), if_neg hj, if_neg (by omega)]
          exact haw
    · rcases Nat.lt_or_gt_of_ne hj with h | h
      · exact (absF_tok hn hG hw hv haw hav h).symm
      · exact absF_tok hn hG hv hw hav haw h

theorem absF_diamond {n : ℕ} (hn : 1 ≤ n) {s a b : Var → ℕ} (hG : absF_Good n s)
    (ha : AStep n s a) (hb : AStep n s b) (hab : a ≠ b) :
    ∃ c, AStep n a c ∧ AStep n b c ∧ absF_lab a c = absF_lab s b ∧ absF_lab b c = absF_lab s a ∧
      (Label.isOrdinary (absF_lab s a) = false ∨ Label.isOrdinary (absF_lab s b) = false) ∧
      ∀ k, (Label.isTriple k (absF_lab s a) = false ∨ Label.isTriple k (absF_lab s b) = false) := by
  obtain ⟨v, hv, hea, hnea⟩ := absF_step_form hG.1 ha
  obtain ⟨w, hw, heb, hneb⟩ := absF_step_form hG.1 hb
  generalize a v = r at hea hnea
  generalize b w = r' at heb hneb
  subst hea heb
  have hav : absF_AV n s v r = true := (absF_bridge hn hG.1 hG.2.1 hv r).1 ha
  have haw : absF_AV n s w r' = true := (absF_bridge hn hG.1 hG.2.1 hw r').1 hb
  have hne : ¬ (v = w ∧ r = r') := by rintro ⟨rfl, rfl⟩; exact hab rfl
  obtain ⟨hvw, hAV, hE4, hsame⟩ := absF_move hn hG hv hw hav haw hne
  obtain ⟨-, hAV', -, -⟩ := absF_move hn hG hw hv haw hav
    (by rintro ⟨h1, h2⟩; exact hne ⟨h1.symm, h2.symm⟩)
  have ha' : s w ≠ r' := hneb
  refine ⟨Function.update (Function.update s v r) w r', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (absF_bridge hn ha.1 ha.2.1 hw r').2 hAV
  · rw [Function.update_comm hvw]; exact (absF_bridge hn hb.1 hb.2.1 hv r).2 hAV'
  · rw [absF_lab_update _ _ _ (by rw [Function.update_of_ne (Ne.symm hvw)]; exact hneb),
      absF_lab_update _ _ _ hneb]
  · rw [Function.update_comm hvw,
      absF_lab_update _ _ _ (by rw [Function.update_of_ne hvw]; exact hnea),
      absF_lab_update _ _ _ hnea]
  · rw [absF_lab_update _ _ _ hnea, absF_lab_update _ _ _ hneb, absF_ord_lbl, absF_ord_lbl]
    rcases hE4 with h | h
    · left; simp [h]
    · right; simp [h]
  · intro k
    rw [absF_lab_update _ _ _ hnea, absF_lab_update _ _ _ hneb]
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    obtain ⟨j1, c1⟩ := absF_triple_lbl v r k hc.1
    obtain ⟨j2, c2⟩ := absF_triple_lbl w r' k hc.2
    obtain ⟨hcc, n1, n2⟩ := hsame (by omega)
    rcases hE4 with h | h
    · have h3 : absF_cv v = 3 := by simp [absF_isE4] at h; exact h.1
      rcases c2 with c2 | c2
      · exact n1 ⟨h, c2⟩
      · exact hcc (by omega)
    · have h3 : absF_cv w = 3 := by simp [absF_isE4] at h; exact h.1
      rcases c1 with c1 | c1
      · exact n2 ⟨h, c1⟩
      · exact hcc (by omega)

/-! ## Good states -/

theorem absF_good_step {n : ℕ} (hn : 1 ≤ n) {s a : Var → ℕ} (hG : absF_Good n s)
    (h : AStep n s a) : absF_Good n a := by
  refine ⟨h.1, h.2.1, ?_⟩
  obtain ⟨v, hv, hea, hne⟩ := absF_step_form hG.1 h
  generalize a v = r at hea hne
  subst hea
  exact absF_inv_step hn hG.2.2 hv ((absF_bridge hn hG.1 hG.2.1 hv r).1 h)

theorem absF_good_zero {n : ℕ} : absF_Good n zeroS := by
  refine ⟨fun v => ⟨fun _ => by cases v <;> simp [zeroS, Var.numValues], fun _ => rfl⟩,
    fun i _ _ => by simp [zeroS], ?_⟩
  have hz : ∀ k, absF_lay zeroS k = absF_Z := by
    intro k; unfold absF_lay; split_ifs <;> rfl
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [hz, hz]; cases decide (k = 0) <;> decide
  · rw [hz]; cases decide (n = 1) <;> decide

theorem absF_path_good {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) : ∀ j ≤ ℓ, absF_Good n (f j) := by
  intro j
  induction j with
  | zero => intro _; rw [h0]; exact absF_good_zero
  | succ j ih => intro hj; exact absF_good_step hn (ih (by omega)) (hstep j (by omega))

theorem absF_step_lab {n : ℕ} (hn : 1 ≤ n) {s s' : Var → ℕ} (hG : absF_Good n s)
    (h : AStep n s s') :
    LRealizes s s' (absF_lab s s') ∧ ∀ l, LRealizes s s' l → l = absF_lab s s' := by
  obtain ⟨v, hv, hea, hne⟩ := absF_step_form hG.1 h
  generalize s' v = r at hea hne
  subst hea
  rw [absF_lab_update _ _ _ hne]
  exact ⟨absF_lreal hn hG hv ((absF_bridge hn hG.1 hG.2.1 hv r).1 h),
    fun l hl => absF_lreal_unique hne hl⟩

/-! ## Main theorem -/

theorem abs_maximal (n : ℕ) (hn : 1 ≤ n) (μ : (Var → ℕ) → ℕ)
    (hμ : ∀ s s', IsAssignment n s → ValidStates n s → AStep n s s' → μ s' < μ s)
    (ℓ : ℕ) (f : ℕ → Var → ℕ) (h0 : f 0 = zeroS) (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1)))
    (hmax : ∀ s', ¬ AStep n (f ℓ) s') :
    ∃ L : List Label, L.length = ℓ ∧ (∀ j l, L[j]? = some l → LRealizes (f j) (f (j + 1)) l) ∧
      IsRearrangement (P n) L := by
  obtain ⟨g, hg0, hgs, hgm⟩ := abs_canonical n hn
  have hgs' : ∀ j < (P n).length, AStep n (g j) (g (j + 1)) := fun j hj => (hgs j hj).1
  have main : ∀ p : Label → Bool, (∀ s a b, absF_Good n s → AStep n s a → AStep n s b → a ≠ b →
      p (absF_lab s a) = false ∨ p (absF_lab s b) = false) →
      ℓ = (P n).length ∧ (absF_labs absF_lab f ℓ).filter p =
        (absF_labs absF_lab g (P n).length).filter p := by
    intro p hp
    refine absF_gen (AStep n) absF_lab (absF_Good n) μ
      (fun s a hs h => hμ s a hs.1 hs.2.1 h) (fun s a hs h => absF_good_step hn hs h) p ?_
      zeroS absF_good_zero f g ℓ _ h0 hg0 hstep hgs' hmax hgm
    intro s a b hs ha hb hab
    obtain ⟨c, h1, h2, h3, h4, -, -⟩ := absF_diamond hn hs ha hb hab
    exact ⟨c, h1, h2, h3, h4, hp s a b hs ha hb hab⟩
  have hgP : absF_labs absF_lab g (P n).length = P n := by
    apply List.ext_getElem (by simp [absF_labs])
    intro j h1 h2
    simp only [absF_labs, List.getElem_map, List.getElem_range]
    obtain ⟨hst, hl⟩ := hgs j h2
    have hGj := absF_path_good hn hg0 hgs' j h2.le
    exact ((absF_step_lab hn hGj hst).2 _ (hl _ (List.getElem?_eq_getElem h2))).symm
  obtain ⟨hlen, hord⟩ := main Label.isOrdinary (fun s a b hs ha hb hab =>
    (absF_diamond hn hs ha hb hab).choose_spec.2.2.2.2.1)
  refine ⟨absF_labs absF_lab f ℓ, by simp [absF_labs], ?_, ?_⟩
  · intro j l hl
    have hj : j < ℓ := by
      by_contra hj
      rw [List.getElem?_eq_none (by simp [absF_labs]; omega)] at hl
      cases hl
    simp only [absF_labs, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.some.injEq] at hl
    subst hl
    exact (absF_step_lab hn (absF_path_good hn h0 hstep j hj.le) (hstep j hj)).1
  · refine ⟨by rw [hord, hgP], fun k => ?_⟩
    rw [(main (Label.isTriple k) (fun s a b hs ha hb hab =>
      (absF_diamond hn hs ha hb hab).choose_spec.2.2.2.2.2 k)).2, hgP]
end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) (μ : (Var → ℕ) → ℕ)
    (hμ : ∀ s s', IsAssignment n s → ValidStates n s → AStep n s s' → μ s' < μ s)
    (ℓ : ℕ) (f : ℕ → Var → ℕ) (h0 : f 0 = zeroS) (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1)))
    (hmax : ∀ s', ¬ AStep n (f ℓ) s') :
    ∃ L : List Label, L.length = ℓ ∧ (∀ j l, L[j]? = some l → LRealizes (f j) (f (j + 1)) l) ∧
      IsRearrangement (P n) L := by
  apply TwoOptAllExp.TSP.abs_maximal <;> assumption
