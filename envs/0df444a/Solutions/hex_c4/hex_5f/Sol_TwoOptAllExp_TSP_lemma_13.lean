-- Prove2me | solution 1 for TwoOptAllExp.TSP.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:58:11.897547+00:00
-- url     : https://prove2.me/submissions/2b99dcc1-d537-4954-b4a5-044377afafaf

import Mathlib
import Theorems.hex_a3.hex_02.Thm_TwoOptAllExp_TSP_abs_canonical
import Theorems.hex_9f.hex_b6.Thm_TwoOptAllExp_TSP_length_P
import Theorems.hex_43.hex_47.Thm_TwoOptAllExp_TSP_states_determine_tour
import Theorems.hex_85.hex_5e.Thm_TwoOptAllExp_TSP_lemma_11
import Theorems.hex_50.hex_af.Thm_TwoOptAllExp_TSP_lemma_12
import Theorems.hex_2a.hex_75.Thm_TwoOptAllExp_TSP_completion_restriction
import Definitions.hex_6d.hex_ca.Def_TwoOptAllExp_TSP_Canonical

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

namespace TwoOptAllExp.TSP

/-- The all-zero assignment is a valid assignment. -/
theorem c14_zero_valid (n : ℕ) : IsAssignment n zeroS ∧ ValidStates n zeroS := by
  refine ⟨fun v => ⟨fun _ => ?_, fun _ => rfl⟩, fun i _ _ => ?_⟩
  · cases v <;> simp [zeroS, Var.numValues]
  · simp [zeroS]

/-- Bridge: for tours of `G_n`, an improving move is exactly an abstract step of their states. -/
theorem c14_improving_iff (n : ℕ) (hn : 1 ≤ n) (τ σ : (space n).Sol) :
    (space n).IsImprovingMove τ σ ↔ AStep n (statesOf n τ.1) (statesOf n σ.1) := by
  obtain ⟨hSD1, hSD2, -⟩ := states_determine_tour n hn
  obtain ⟨hL1, hL2, hL3⟩ := lemma_11 n hn
  obtain ⟨hτa, hτe⟩ := hSD1 τ.1 τ.2
  obtain ⟨hσa, hσe⟩ := hSD1 σ.1 σ.2
  have hτv : ValidStates n (statesOf n τ.1) := (hL1 _ hτa).1 (by rw [hτe]; exact τ.2)
  have hσv : ValidStates n (statesOf n σ.1) := (hL1 _ hσa).1 (by rw [hσe]; exact σ.2)
  constructor
  · intro h
    have hsw : IsKSwap 2 τ.1 σ.1 := h.1
    have hne : τ.1 ≠ σ.1 := by
      intro heq
      have := h.2
      simp only [SearchSpace.gain, space, tspSpace, if_true] at this
      rw [heq] at this
      simp at this
    obtain ⟨v, hv, huniq⟩ := hL2 τ.1 σ.1 τ.2 σ.2 hne hsw
    have hw : ∀ w, w ≠ v → statesOf n τ.1 w = statesOf n σ.1 w := by
      intro w hw
      by_contra hc
      exact hw (huniq w hc)
    have hexc := (hL3 _ _ v hτa hσa hτv hσv hv hw).1 (by rw [hτe, hσe]; exact hsw)
    have hT := (lemma_12 n hn τ σ h.1 v hv hw).1 h
    refine ⟨hσa, hσv, v, fun w hw' => (hw w hw').symm, hv, ?_, hT⟩
    simpa [exceptionPairs] using hexc
  · rintro ⟨-, -, v, hw, hv, hexc, hT⟩
    have hw' : ∀ w, w ≠ v → statesOf n τ.1 w = statesOf n σ.1 w := fun w h => (hw w h).symm
    have hsw := (hL3 _ _ v hτa hσa hτv hσv hv hw').2 (by simpa [exceptionPairs] using hexc)
    rw [hτe, hσe] at hsw
    exact (lemma_12 n hn τ σ hsw v hv hw').2 hT

/-- The solution of `space n` given by a valid assignment. -/
def c14_sol (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s ∧ ValidStates n s) :
    (space n).Sol :=
  ⟨tourOf n s, ((lemma_11 n hn).1 s hs.1).2 hs.2⟩

theorem c14_statesOf_sol (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ)
    (hs : IsAssignment n s ∧ ValidStates n s) :
    statesOf n (c14_sol n hn s hs).1 = s :=
  (states_determine_tour n hn).2.1 s hs.1 hs.2

/-- `AStep` preserves being a valid assignment. -/
theorem c14_astep_valid {n : ℕ} {s s' : Var → ℕ} (h : AStep n s s') :
    IsAssignment n s' ∧ ValidStates n s' := ⟨h.1, h.2.1⟩

theorem c14_tau0 (n : ℕ) (hn : 1 ≤ n) : tau0 n = tourOf n zeroS := by
  obtain ⟨hSD1, -, hSD3⟩ := states_determine_tour n hn
  have ht := (completion_restriction n hn).1
  have h1 := (hSD1 _ ht).2
  have h2 : statesOf n (tau0 n) = zeroS := funext hSD3
  rw [h2] at h1
  exact h1.symm

theorem c14_measure (n : ℕ) (hn : 1 ≤ n) (s s' : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) (h : AStep n s s') :
    edgeSetWeight (weight n) (tourOf n s') < edgeSetWeight (weight n) (tourOf n s) := by
  have hi := (c14_improving_iff n hn (c14_sol n hn s ⟨hs, hv⟩) (c14_sol n hn s' (c14_astep_valid h))).2
    (by rw [c14_statesOf_sol, c14_statesOf_sol]; exact h)
  have := hi.2
  simp only [SearchSpace.gain, space, tspSpace, if_true, c14_sol] at this
  omega

/-- Counting the `E^4` changes: a rearrangement of `P` has the length of `P`. -/
theorem c14_length_of_rearr {P L : List Label} (h : IsRearrangement P L) : L.length = P.length := by
  obtain ⟨h1, h2⟩ := h
  have hperm : (L.filter (fun l => !l.isOrdinary)).Perm (P.filter (fun l => !l.isOrdinary)) := by
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a.isOrdinary = true
    · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem] <;> simp [ha]
    · have hE : ∃ i, a = .E i 4 := by
        cases a with
        | E i j =>
          rcases j with _ | _ | _ | _ | _ | j <;> simp_all [Label.isOrdinary]
        | _ => simp_all [Label.isOrdinary]
      obtain ⟨i, rfl⟩ := hE
      have hc := congrArg (List.count (Label.E i 4)) (h2 i)
      have hT : Label.isTriple i (Label.E i 4) = true := by simp [Label.isTriple]
      rw [List.count_filter hT, List.count_filter hT] at hc
      rw [List.count_filter (by simp [Label.isOrdinary]), List.count_filter (by simp [Label.isOrdinary])]
      exact hc
  have hL := List.length_eq_length_filter_add (l := L) (f := Label.isOrdinary)
  have hP := List.length_eq_length_filter_add (l := P) (f := Label.isOrdinary)
  rw [hL, hP, h1, hperm.length_eq]


/-- Corollary 14 (milestone statement). -/
theorem corollary_14_proof (n : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → (space n).Sol, (t 0).1 = tau0 n ∧ (space n).IsMaximalSeq (P n).length t ∧
      HasLabels n (P n).length t (P n)) ∧
    ∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (t 0).1 = tau0 n → (space n).IsMaximalSeq ℓ t →
      (∃ L : List Label, HasLabels n ℓ t L ∧ IsRearrangement (P n) L) ∧
        (n = 1 → ℓ = 3) ∧ (2 ≤ n → ℓ = 9 * 2 ^ (n - 1) - 7) := by
  constructor
  · obtain ⟨f, hf0, hfs, hfmax⟩ := abs_canonical n hn
    set len := (P n).length with hlen
    have hval : ∀ j, j ≤ len → IsAssignment n (f j) ∧ ValidStates n (f j) := by
      intro j hj
      induction j with
      | zero => rw [hf0]; exact c14_zero_valid n
      | succ j ih => exact c14_astep_valid (hfs j (by omega)).1
    let t : ℕ → (space n).Sol := fun j => c14_sol n hn (f (min j len)) (hval _ (min_le_right _ _))
    have ht : ∀ j, statesOf n (t j).1 = f (min j len) := fun j => c14_statesOf_sol n hn _ _
    refine ⟨t, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · show tourOf n (f (min 0 len)) = tau0 n
      rw [c14_tau0 n hn]; simp [hf0]
    · intro j hj
      rw [c14_improving_iff n hn, ht, ht, min_eq_left (by omega), min_eq_left (by omega)]
      exact (hfs j hj).1
    · intro σ _
      by_contra hc
      push Not at hc
      have hi : (space n).IsImprovingMove (t len) σ := ⟨by assumption, hc⟩
      rw [c14_improving_iff n hn, ht, min_self] at hi
      exact hfmax _ hi
    · rfl
    · intro j l hl
      have hj : j < len := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.1 hl).1
      have := (hfs j hj).2 l hl
      unfold Realizes
      rw [ht, ht, min_eq_left (by omega), min_eq_left (by omega)]
      exact this
  · intro ℓ t ht0 htmax
    let f : ℕ → Var → ℕ := fun j => statesOf n (t j).1
    have hf0 : f 0 = zeroS := by
      funext v; simp only [f, ht0]; exact (states_determine_tour n hn).2.2 v
    have hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1)) :=
      fun j hj => (c14_improving_iff n hn _ _).1 (htmax.1 j hj)
    have hmax : ∀ s', ¬ AStep n (f ℓ) s' := by
      intro s' hs'
      have hv := c14_astep_valid hs'
      have hi := (c14_improving_iff n hn (t ℓ) (c14_sol n hn s' hv)).2
        (by rw [c14_statesOf_sol]; exact hs')
      have := htmax.2 _ hi.1
      have := hi.2
      omega
    obtain ⟨L, hLlen, hLreal, hLre⟩ := abs_maximal n hn (fun s => edgeSetWeight (weight n) (tourOf n s))
      (fun s s' hs hv h => c14_measure n hn s s' hs hv h) ℓ f hf0 hstep hmax
    have hlenL := c14_length_of_rearr hLre
    refine ⟨⟨L, ⟨hLlen, fun j l hl => hLreal j l hl⟩, hLre⟩, ?_, ?_⟩
    · intro h1; rw [← hLlen, hlenL]; exact (length_P n hn).1 h1
    · intro h2; rw [← hLlen, hlenL]; exact (length_P n hn).2 h2

end TwoOptAllExp.TSP

namespace TwoOptAllExp.TSP

/-! ## Local table checks for Lemma 13 -/

/-- The layer has a pending `E⁴`: `(D, E) = (0, 3)`. -/
def l13F_pendB (y : absF_LS) : Bool := y.2.2.1 == 0 && y.2.2.2 == 3

/-- Pending status: `D → 0` creates it, `E → 4` consumes it, other moves keep it; a pending `E⁴`
is available. -/
def l13F_PI (bot top _f : Bool) (lo x hi : absF_LS) : Bool :=
  bot || ((!l13F_pendB x || absF_av bot top lo x hi 3 4) &&
    absF_allM fun c r => !absF_av bot top lo x hi c r ||
      (if c == 2 && r == 0 then x.2.2.2 == 3
       else if c == 3 && r == 4 then l13F_pendB x
       else l13F_pendB x == l13F_pendB (absF_setc x c r)))

/-- Backward commutation of an available `E⁴` with moves of the same layer. -/
def l13F_BC3 (bot top _f : Bool) (lo x hi : absF_LS) : Bool :=
  bot || !absF_av bot top lo x hi 3 4 ||
    absF_allM fun c r => !absF_av bot top lo (absF_setc x 3 4) hi c r || (c == 3 && r == 0) ||
      absF_av bot top lo x hi c r

/-- Backward commutation of an available `E⁴` with moves of the adjacent layers. -/
def l13F_BC4 (bot _f : Bool) (lo x hi : absF_LS) (tophi : Bool) (hh : absF_LS) : Bool :=
  (!absF_av bot false lo x hi 3 4 || absF_allM fun c r =>
      !absF_av false tophi (absF_setc x 3 4) hi hh c r || absF_av false tophi x hi hh c r) &&
  (!absF_av false tophi x hi hh 3 4 || absF_allM fun c r =>
      !absF_av bot false lo x (absF_setc hi 3 4) c r || absF_av bot false lo x hi c r)

set_option maxRecDepth 100000 in
theorem l13F_chkPI : absF_forW3 l13F_PI = true := by decide

set_option maxRecDepth 100000 in
theorem l13F_chkBC3 : absF_forW3 l13F_BC3 = true := by decide

set_option maxRecDepth 100000 in
theorem l13F_chkBC4 : absF_forW4 l13F_BC4 = true := by decide

/-! ## Pending status of a state -/

/-- `1` if `E_i⁴` is pending in the state `s`, i.e. `(D_i, E_i) = (0, 3)`. -/
def l13F_pendN (s : Var → ℕ) (i : ℕ) : ℕ := if s (.D i) = 0 ∧ s (.E i) = 3 then 1 else 0

theorem l13F_pendB_lay (s : Var → ℕ) {i : ℕ} (hi : i ≠ 0) :
    l13F_pendB (absF_lay s i) = decide (s (.D i) = 0 ∧ s (.E i) = 3) := by
  by_cases h1 : s (.D i) = 0 <;> by_cases h2 : s (.E i) = 3 <;> simp [l13F_pendB, absF_lay, hi, h1, h2]

theorem l13F_AV_D (n : ℕ) (s : Var → ℕ) (i r : ℕ) :
    absF_AV n s (.D i) r = absF_av (decide (i = 0)) (decide (i + 1 = n)) (absF_lo s i)
      (absF_lay s i) (absF_hi n s i) 2 r := rfl

theorem l13F_AV_E (n : ℕ) (s : Var → ℕ) (i r : ℕ) :
    absF_AV n s (.E i) r = absF_av (decide (i = 0)) (decide (i + 1 = n)) (absF_lo s i)
      (absF_lay s i) (absF_hi n s i) 3 r := rfl

/-- The pending table applied at a layer `i ≥ 1`. -/
theorem l13F_PI_at {n : ℕ} {s : Var → ℕ} (hI : absF_Inv n s) {i : ℕ} (hi0 : i ≠ 0) (hin : i < n) :
    (!l13F_pendB (absF_lay s i) || absF_AV n s (.E i) 4) = true ∧
      ∀ c r, c < 4 → r < 5 → absF_av false (decide (i + 1 = n)) (absF_lo s i) (absF_lay s i)
        (absF_hi n s i) c r = true →
        (if c == 2 && r == 0 then (absF_lay s i).2.2.2 == 3
         else if c == 3 && r == 4 then l13F_pendB (absF_lay s i)
         else l13F_pendB (absF_lay s i) == l13F_pendB (absF_setc (absF_lay s i) c r)) = true := by
  have h := absF_W3_apply l13F_chkPI hI hin
  have hb : decide (i = 0) = false := by simp [hi0]
  unfold l13F_PI at h
  rw [hb] at h
  simp only [Bool.false_or, Bool.and_eq_true] at h
  refine ⟨by rw [l13F_AV_E, hb]; exact h.1, fun c r hc hr hav => ?_⟩
  have := absF_allM_spec h.2 hc hr
  rw [hav] at this
  simpa using this

theorem l13F_pend_step {n : ℕ} {s : Var → ℕ} (hG : absF_Good n s) {v : Var}
    (hex : v.Exists n) {r : ℕ} (hav : absF_AV n s v r = true) (i : ℕ) :
    [absF_lbl v r].count (.D i 0) + l13F_pendN s i =
      l13F_pendN (Function.update s v r) i + [absF_lbl v r].count (.E i 4) := by
  have hok := absF_Ok_of_exists hex
  have hne := absF_AV_ne hok hav
  by_cases hvD : v = .D i
  · subst hvD
    obtain ⟨hi1, hin⟩ := hex
    have hi0 : i ≠ 0 := by omega
    have hav' := hav
    rw [l13F_AV_D, show decide (i = 0) = false by simp [hi0]] at hav'
    have hT := (l13F_PI_at hG.2.2 hi0 hin).2 2 r (by norm_num) (absF_av_r hav) hav'
    by_cases hr0 : r = 0
    · subst hr0
      have hE : s (.E i) = 3 := by
        simpa [absF_lay, hi0] using hT
      have hD : s (.D i) ≠ 0 := hne
      simp [l13F_pendN, absF_lbl, hE, hD]
    · have hT' : l13F_pendB (absF_lay s i) = l13F_pendB (absF_setc (absF_lay s i) 2 r) := by
        simpa [hr0] using hT
      rw [l13F_pendB_lay s hi0] at hT'
      simp only [absF_setc, l13F_pendB, absF_lay, hi0, if_false] at hT'
      have hl1 : [absF_lbl (.D i) r].count (.D i 0) = 0 := by simp [absF_lbl, hr0]
      have hl2 : [absF_lbl (.D i) r].count (.E i 4) = 0 := by simp [absF_lbl]
      rw [hl1, hl2]
      unfold l13F_pendN
      simp only [Function.update_self, Function.update_of_ne (show (Var.E i) ≠ Var.D i by simp)]
      by_cases hc : s (.D i) = 0 ∧ s (.E i) = 3
      · exfalso; simp [hc, hr0] at hT'
      · simp [hc, hr0]
  · by_cases hvE : v = .E i
    · subst hvE
      obtain ⟨hi1, hin⟩ := hex
      have hi0 : i ≠ 0 := by omega
      have hav' := hav
      rw [l13F_AV_E, show decide (i = 0) = false by simp [hi0]] at hav'
      have hT := (l13F_PI_at hG.2.2 hi0 hin).2 3 r (by norm_num) (absF_av_r hav) hav'
      by_cases hr4 : r = 4
      · subst hr4
        have hp : s (.D i) = 0 ∧ s (.E i) = 3 := by
          rw [show (if (3 == 2 && 4 == 0) = true then (absF_lay s i).2.2.2 == 3
            else if (3 == 3 && 4 == 4) = true then l13F_pendB (absF_lay s i)
            else l13F_pendB (absF_lay s i) == l13F_pendB (absF_setc (absF_lay s i) 3 4)) =
              l13F_pendB (absF_lay s i) by rfl, l13F_pendB_lay s hi0] at hT
          simpa using hT
        simp [l13F_pendN, absF_lbl, hp]
      · have hT' : l13F_pendB (absF_lay s i) = l13F_pendB (absF_setc (absF_lay s i) 3 r) := by
          simpa [hr4] using hT
        rw [l13F_pendB_lay s hi0] at hT'
        simp only [absF_setc, l13F_pendB, absF_lay, hi0, if_false] at hT'
        have hl1 : [absF_lbl (.E i) r].count (.D i 0) = 0 := by simp [absF_lbl]
        have hl2 : [absF_lbl (.E i) r].count (.E i 4) = 0 := by simp [absF_lbl, hr4]
        rw [hl1, hl2]
        unfold l13F_pendN
        simp only [Function.update_self, Function.update_of_ne (show (Var.D i) ≠ Var.E i by simp)]
        by_cases hc : s (.D i) = 0 ∧ s (.E i) = 3
        · exfalso; simp [hc] at hT'; omega
        · by_cases hc' : s (.D i) = 0 ∧ r = 3
          · exfalso; simp [hc'] at hT'; exact hc ⟨hc'.1, by omega⟩
          · simp [hc, hc']
    · have hl1 : [absF_lbl v r].count (.D i 0) = 0 := by
        simp only [List.count_singleton, beq_iff_eq]
        rw [if_neg]
        intro h
        have := congrArg Label.var h
        rw [absF_lbl_var] at this
        exact hvD this
      have hl2 : [absF_lbl v r].count (.E i 4) = 0 := by
        simp only [List.count_singleton, beq_iff_eq]
        rw [if_neg]
        intro h
        have := congrArg Label.var h
        rw [absF_lbl_var] at this
        exact hvE this
      rw [hl1, hl2]
      unfold l13F_pendN
      rw [Function.update_of_ne (Ne.symm hvD), Function.update_of_ne (Ne.symm hvE)]
      omega

theorem l13F_labs_concat {S L : Type} (lab : S → S → L) (f : ℕ → S) (m : ℕ) :
    absF_labs lab f (m + 1) = absF_labs lab f m ++ [lab (f m) (f (m + 1))] := by
  simp [absF_labs, List.range_succ]

theorem l13F_inv {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) :
    ∀ ℓ, (∀ j < ℓ, AStep n (f j) (f (j + 1))) → ∀ i,
      (absF_labs absF_lab f ℓ).count (.D i 0) =
        (absF_labs absF_lab f ℓ).count (.E i 4) + l13F_pendN (f ℓ) i := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ i
    simp [absF_labs, l13F_pendN, h0, zeroS]
  | succ ℓ ih =>
    intro hstep i
    have ih' := ih (fun j hj => hstep j (by omega)) i
    have hG := absF_path_good hn h0 hstep ℓ (by omega)
    have hst := hstep ℓ (by omega)
    obtain ⟨v, hv, he, hne⟩ := absF_step_form hG.1 hst
    have hav : absF_AV n (f ℓ) v (f (ℓ + 1) v) = true := by
      have := (absF_bridge hn hG.1 hG.2.1 hv (f (ℓ + 1) v)).1 (by rw [← he]; exact hst)
      exact this
    have hlab : absF_lab (f ℓ) (f (ℓ + 1)) = absF_lbl v (f (ℓ + 1) v) := by
      rw [he, absF_lab_update _ _ _ hne]; simp
    have key := l13F_pend_step hG hv hav i
    rw [← he, ← hlab] at key
    rw [l13F_labs_concat, List.count_append, List.count_append]
    omega

/-! ## Pending `E⁴` changes are available -/

theorem l13F_pend_av {n : ℕ} {s : Var → ℕ} (hG : absF_Good n s) {i : ℕ}
    (hD : s (.D i) = 0) (hE : s (.E i) = 3) :
    (Var.E i).Exists n ∧ absF_AV n s (.E i) 4 = true := by
  have hex : (Var.E i).Exists n := by
    by_contra h
    have := (hG.1 (.E i)).2 h
    omega
  refine ⟨hex, ?_⟩
  obtain ⟨hi1, hin⟩ := hex
  have hi0 : i ≠ 0 := by omega
  have h := (l13F_PI_at hG.2.2 hi0 hin).1
  rw [l13F_pendB_lay s hi0] at h
  simpa [hD, hE] using h

theorem l13F_E4_pend {n : ℕ} {s : Var → ℕ} (hG : absF_Good n s) {i : ℕ}
    (hex : (Var.E i).Exists n) (h4 : absF_AV n s (.E i) 4 = true) :
    s (.D i) = 0 ∧ s (.E i) = 3 := by
  obtain ⟨hi1, hin⟩ := hex
  have hi0 : i ≠ 0 := by omega
  have hav' := h4
  rw [l13F_AV_E, show decide (i = 0) = false by simp [hi0]] at hav'
  have hT := (l13F_PI_at hG.2.2 hi0 hin).2 3 4 (by norm_num) (by norm_num) hav'
  rw [show (if (3 == 2 && 4 == 0) = true then (absF_lay s i).2.2.2 == 3
    else if (3 == 3 && 4 == 4) = true then l13F_pendB (absF_lay s i)
    else l13F_pendB (absF_lay s i) == l13F_pendB (absF_setc (absF_lay s i) 3 4)) =
      l13F_pendB (absF_lay s i) by rfl, l13F_pendB_lay s hi0] at hT
  simpa using hT

/-! ## Backward commutation of an available `E⁴` -/

theorem l13F_bc {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) {i : ℕ}
    (hi : (Var.E i).Exists n) (h4 : absF_AV n s (.E i) 4 = true) {w : Var} (hw : w.Exists n)
    {r : ℕ} (hav : absF_AV n (Function.update s (.E i) 4) w r = true)
    (hne : ¬ (w = .E i ∧ r = 0)) : absF_AV n s w r = true := by
  have hok := absF_Ok_of_exists hi
  have hokw := absF_Ok_of_exists hw
  have hjw := absF_jv_lt hn hw
  obtain ⟨hi1, hin⟩ := hi
  rw [absF_AV_update n s hok] at hav
  rw [show absF_jv (Var.E i) = i from rfl, show absF_cv (Var.E i) = 3 from rfl] at hav
  rw [l13F_AV_E] at h4
  by_cases hj : absF_jv w = i
  · rw [if_neg (by omega), if_pos hj, if_neg (by omega), hj] at hav
    have h := absF_W3_apply l13F_chkBC3 hG.2.2 hin
    have hb : decide (i = 0) = false := by simp; omega
    unfold l13F_BC3 at h
    rw [hb] at h hav h4
    rw [h4] at h
    simp only [Bool.false_or, Bool.not_true] at h
    have h' := absF_allM_spec h (absF_cv_lt w) (absF_av_r hav)
    rw [hav] at h'
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨hc, hr⟩ | h'
    · exfalso
      have : w = .E i := absF_inj hokw (absF_Ok_of_exists (show (Var.E i).Exists n from ⟨hi1, hin⟩))
        (by rw [hj]; rfl) (by rw [hc]; rfl)
      exact hne ⟨this, hr⟩
    · unfold absF_AV; rw [hj, hb]; exact h'
  · by_cases hj1 : absF_jv w = i + 1
    · rw [if_pos ⟨by omega, hj1⟩, if_neg (by omega), if_neg (by omega), hj1] at hav
      have h := absF_W4_apply l13F_chkBC4 hG.2.2 (j := i) (by omega)
      unfold l13F_BC4 at h
      simp only [Bool.and_eq_true] at h
      have e1 : decide (i + 1 = n) = false := by simp; omega
      have e2 : absF_hi n s i = absF_lay s (i + 1) := by simp [absF_hi, show i + 1 ≠ n by omega]
      rw [e1, e2] at h4
      have h1 := h.1
      rw [h4] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      have e3 : decide (i + 1 + 1 = n) = decide (i + 2 = n) := by simp
      have e4 : decide (i + 1 = 0) = false := by simp
      rw [e3, e4] at hav
      have h' := absF_allM_spec h1 (absF_cv_lt w) (absF_av_r hav)
      rw [hav] at h'
      simp only [Bool.not_true, Bool.false_or] at h'
      unfold absF_AV
      rw [hj1, e3, e4, show absF_lo s (i + 1) = absF_lay s i by simp [absF_lo]]
      exact h'
    · by_cases hj2 : absF_jv w + 1 = i
      · subst hj2
        set j := absF_jv w with hjdef
        rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, rfl⟩] at hav
        have h := absF_W4_apply l13F_chkBC4 hG.2.2 (j := j) (by omega)
        unfold l13F_BC4 at h
        simp only [Bool.and_eq_true] at h
        have e3 : decide (j + 1 + 1 = n) = decide (j + 2 = n) := by simp
        have e4 : decide (j + 1 = 0) = false := by simp
        rw [e3, e4, show absF_lo s (j + 1) = absF_lay s j by simp [absF_lo]] at h4
        have h2 := h.2
        rw [h4] at h2
        simp only [Bool.not_true, Bool.false_or] at h2
        have e1 : decide (j + 1 = n) = false := by simp; omega
        have e2 : absF_hi n s j = absF_lay s (j + 1) := by simp [absF_hi, show j + 1 ≠ n by omega]
        rw [e1] at hav
        have h' := absF_allM_spec h2 (absF_cv_lt w) (absF_av_r hav)
        rw [hav] at h'
        simp only [Bool.not_true, Bool.false_or] at h'
        unfold absF_AV
        rw [← hjdef, e1, e2]
        exact h'
      · rw [if_neg (by omega), if_neg hj, if_neg (by omega)] at hav
        exact hav

/-! ## Peeling `E⁴` steps off the front of a run -/

theorem l13F_peel {n : ℕ} (hn : 1 ≤ n) : ∀ (k : ℕ) (h : ℕ → Var → ℕ), absF_Good n (h 0) →
    (∀ j < k, AStep n (h j) (h (j + 1)) ∧ Label.isOrdinary (absF_lab (h j) (h (j + 1))) = false) →
    ∀ (v : Var) (r : ℕ), v.Exists n → absF_AV n (h k) v r = true →
      Label.isOrdinary (absF_lbl v r) = true →
      absF_AV n (h 0) v r = true ∨ ∃ i, v = .E i ∧ r = 0 ∧ h 0 (.D i) = 0 ∧ h 0 (.E i) = 3 := by
  intro k
  induction k with
  | zero => intro h _ _ v r _ hav _; exact Or.inl hav
  | succ k ih =>
    intro h hG hsteps v r hv hav hord
    obtain ⟨hst, hlab⟩ := hsteps 0 (by omega)
    have hG1 := absF_good_step hn hG hst
    have ih' := ih (fun j => h (j + 1)) hG1 (fun j hj => hsteps (j + 1) (by omega)) v r hv hav hord
    obtain ⟨w, hw, he, hne⟩ := absF_step_form hG.1 hst
    have hav1 : absF_AV n (h 0) w (h 1 w) = true :=
      (absF_bridge hn hG.1 hG.2.1 hw (h 1 w)).1 (by rw [← he]; exact hst)
    have hl : absF_lab (h 0) (h 1) = absF_lbl w (h 1 w) := by
      rw [he, absF_lab_update _ _ _ hne]; simp
    rw [hl, absF_ord_lbl] at hlab
    simp only [Bool.not_eq_false', absF_isE4, Bool.and_eq_true, beq_iff_eq] at hlab
    obtain ⟨hc, hr⟩ := hlab
    obtain ⟨i0, rfl⟩ : ∃ i0, w = .E i0 := by
      cases w <;> simp [absF_cv] at hc
      exact ⟨_, rfl⟩
    rw [hr] at hav1 he
    have hp0 := l13F_E4_pend hG hw hav1
    rcases ih' with h1 | ⟨i, rfl, rfl, hD, hE⟩
    · by_cases hvr : v = .E i0 ∧ r = 0
      · obtain ⟨rfl, rfl⟩ := hvr
        exact Or.inr ⟨i0, rfl, rfl, hp0⟩
      · rw [he] at h1
        exact Or.inl (l13F_bc hn hG hw hav1 hv h1 hvr)
    · right
      have hii : i ≠ i0 := by
        rintro rfl
        rw [he] at hE
        simp at hE
      rw [he] at hD hE
      rw [Function.update_of_ne (by simp)] at hD
      rw [Function.update_of_ne (by simpa using hii)] at hE
      exact ⟨i, rfl, rfl, hD, hE⟩

/-! ## Runs, maximal extensions, rearrangements -/

theorem l13F_good_run {n : ℕ} (hn : 1 ≤ n) {g : ℕ → Var → ℕ} (hG : absF_Good n (g 0)) {m : ℕ}
    (hg : ∀ j < m, AStep n (g j) (g (j + 1))) : ∀ j ≤ m, absF_Good n (g j) := by
  intro j
  induction j with
  | zero => intro _; exact hG
  | succ j ih => intro hj; exact absF_good_step hn (ih (by omega)) (hg j (by omega))

theorem l13F_ext {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hG : absF_Good n s) :
    ∃ (m : ℕ) (g : ℕ → Var → ℕ), g 0 = s ∧ (∀ j < m, AStep n (g j) (g (j + 1))) ∧
      ∀ a, ¬ AStep n (g m) a :=
  absF_exists_max (AStep n) (absF_Good n) (fun s => edgeSetWeight (weight n) (tourOf n s))
    (fun s a hs h => c14_measure n hn s a hs.1 hs.2.1 h) (fun _ _ hs h => absF_good_step hn hs h)
    s hG

theorem l13F_labs_append {S L : Type} (lab : S → S → L) (F f g : ℕ → S) (ℓ m : ℕ)
    (hf : ∀ j ≤ ℓ, F j = f j) (hg : ∀ j ≤ m, F (ℓ + j) = g j) :
    absF_labs lab F (ℓ + m) = absF_labs lab f ℓ ++ absF_labs lab g m := by
  unfold absF_labs
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [hf j hj.le, hf (j + 1) hj]
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp_apply]
    rw [hg j hj.le, show ℓ + j + 1 = ℓ + (j + 1) by omega, hg (j + 1) hj]

theorem l13F_rearr {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) {g : ℕ → Var → ℕ} (hg0 : g 0 = f ℓ) {m : ℕ}
    (hg : ∀ j < m, AStep n (g j) (g (j + 1))) (hgm : ∀ a, ¬ AStep n (g m) a) :
    IsRearrangement (P n) (absF_labs absF_lab f ℓ ++ absF_labs absF_lab g m) := by
  let F : ℕ → Var → ℕ := fun j => if j ≤ ℓ then f j else g (j - ℓ)
  have hFf : ∀ j ≤ ℓ, F j = f j := fun j hj => by simp [F, hj]
  have hFg : ∀ j, F (ℓ + j) = g j := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [F, hg0]
    · simp [F, show ¬ (ℓ + j ≤ ℓ) by omega]
  have hF0 : F 0 = zeroS := by rw [hFf 0 (Nat.zero_le _), h0]
  have hFs : ∀ j < ℓ + m, AStep n (F j) (F (j + 1)) := by
    intro j hj
    by_cases hjl : j < ℓ
    · rw [hFf j hjl.le, hFf (j + 1) hjl]; exact hstep j hjl
    · obtain ⟨k, rfl⟩ : ∃ k, j = ℓ + k := ⟨j - ℓ, by omega⟩
      rw [hFg k, show ℓ + k + 1 = ℓ + (k + 1) by omega, hFg (k + 1)]
      exact hg k (by omega)
  have hFm : ∀ a, ¬ AStep n (F (ℓ + m)) a := by rw [hFg m]; exact hgm
  obtain ⟨L, hLlen, hLr, hre⟩ := abs_maximal n hn (fun s => edgeSetWeight (weight n) (tourOf n s))
    (fun s s' hs hv h => c14_measure n hn s s' hs hv h) (ℓ + m) F hF0 hFs hFm
  have hGF := absF_path_good hn hF0 hFs
  have hL : L = absF_labs absF_lab F (ℓ + m) := by
    apply List.ext_getElem (by simp [absF_labs, hLlen])
    intro j h1 h2
    have hj : j < ℓ + m := by rw [← hLlen]; exact h1
    simp only [absF_labs, List.getElem_map, List.getElem_range]
    exact (absF_step_lab hn (hGF j hj.le) (hFs j hj)).2 _ (hLr j _ (List.getElem?_eq_getElem h1))
  rw [hL, l13F_labs_append absF_lab F f g ℓ m hFf (fun j _ => hFg j)] at hre
  exact hre

theorem l13F_ext_filter {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) :
    ∃ (m : ℕ) (g : ℕ → Var → ℕ), g 0 = f ℓ ∧ (∀ j < m, AStep n (g j) (g (j + 1))) ∧
      (∀ a, ¬ AStep n (g m) a) ∧
      (absF_labs absF_lab f ℓ).filter Label.isOrdinary ++
        (absF_labs absF_lab g m).filter Label.isOrdinary = hatP n := by
  obtain ⟨m, g, hg0, hg, hgm⟩ := l13F_ext hn (absF_path_good hn h0 hstep ℓ le_rfl)
  refine ⟨m, g, hg0, hg, hgm, ?_⟩
  rw [← List.filter_append]
  exact (l13F_rearr hn h0 hstep hg0 hg hgm).1

theorem l13F_prefix {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) :
    (absF_labs absF_lab f ℓ).filter Label.isOrdinary <+: hatP n := by
  obtain ⟨m, g, -, -, -, h⟩ := l13F_ext_filter hn h0 hstep
  exact ⟨_, h⟩

theorem l13F_pending_iff {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) (i : ℕ) :
    Pending (absF_labs absF_lab f ℓ) i ↔ f ℓ (.D i) = 0 ∧ f ℓ (.E i) = 3 := by
  unfold Pending
  rw [l13F_inv hn h0 ℓ hstep i]
  unfold l13F_pendN
  split_ifs with h <;> simp [h]

/-! ## The abstract statements -/

theorem l13F_A2 {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) {a : Var → ℕ} (ha : AStep n (f ℓ) a) :
    nextChange n (absF_labs absF_lab f ℓ) = some (absF_lab (f ℓ) a) ∨
      ∃ i, absF_lab (f ℓ) a = .E i 4 ∧ Pending (absF_labs absF_lab f ℓ) i := by
  let f' : ℕ → Var → ℕ := fun j => if j ≤ ℓ then f j else a
  have hf'f : ∀ j ≤ ℓ, f' j = f j := fun j hj => by simp [f', hj]
  have hf'a : f' (ℓ + 1) = a := by simp [f']
  have hstep' : ∀ j < ℓ + 1, AStep n (f' j) (f' (j + 1)) := by
    intro j hj
    by_cases hjl : j < ℓ
    · rw [hf'f j hjl.le, hf'f (j + 1) hjl]; exact hstep j hjl
    · have : j = ℓ := by omega
      subst this
      rw [hf'f j le_rfl, hf'a]; exact ha
  have hlabs : absF_labs absF_lab f' (ℓ + 1) = absF_labs absF_lab f ℓ ++ [absF_lab (f ℓ) a] := by
    rw [l13F_labs_concat, hf'a, hf'f ℓ le_rfl]
    congr 1
    unfold absF_labs
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [hf'f j hj.le, hf'f (j + 1) hj]
  have hpre := l13F_prefix hn (f := f') (by rw [hf'f 0 (Nat.zero_le _), h0]) hstep'
  rw [hlabs, List.filter_append] at hpre
  by_cases hord : Label.isOrdinary (absF_lab (f ℓ) a) = true
  · left
    simp only [List.filter_cons, hord, if_true, List.filter_nil] at hpre
    obtain ⟨t, ht⟩ := hpre
    unfold nextChange
    rw [← ht]
    simp
  · right
    have hG := absF_path_good hn h0 hstep ℓ le_rfl
    obtain ⟨v, hv, he, hne⟩ := absF_step_form hG.1 ha
    have hav : absF_AV n (f ℓ) v (a v) = true :=
      (absF_bridge hn hG.1 hG.2.1 hv (a v)).1 (by rw [← he]; exact ha)
    have hl : absF_lab (f ℓ) a = absF_lbl v (a v) := by
      rw [he, absF_lab_update _ _ _ hne]; simp
    rw [hl, absF_ord_lbl] at hord
    simp [absF_isE4] at hord
    obtain ⟨hc, hr⟩ := hord
    obtain ⟨i, rfl⟩ : ∃ i, v = .E i := by
      cases v <;> simp [absF_cv] at hc
      exact ⟨_, rfl⟩
    rw [hr] at hav
    refine ⟨i, by rw [hl, hr]; rfl, ?_⟩
    rw [l13F_pending_iff hn h0 hstep]
    exact l13F_E4_pend hG hv hav

theorem l13F_first {α : Type} (p : α → Bool) : ∀ (L : List α) (x : α), (L.filter p)[0]? = some x →
    ∃ k, ∃ hk : k < L.length, L[k] = x ∧ p x = true ∧
      ∀ j (hj : j < k), p (L[j]'(by omega)) = false := by
  intro L
  induction L with
  | nil => intro x h; simp at h
  | cons y L ih =>
    intro x h
    by_cases hy : p y = true
    · simp [hy] at h
      subst h
      exact ⟨0, by simp, rfl, hy, fun j hj => absurd hj (by omega)⟩
    · simp [hy] at h
      obtain ⟨k, hk, h1, h2, h3⟩ := ih x h
      refine ⟨k + 1, by simp; omega, by simpa using h1, h2, fun j hj => ?_⟩
      rcases j with _ | j
      · simpa using hy
      · simpa using h3 j (by omega)

theorem l13F_next {n : ℕ} (hn : 1 ≤ n) {f : ℕ → Var → ℕ} (h0 : f 0 = zeroS) {ℓ : ℕ}
    (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1))) {l : Label}
    (hl : nextChange n (absF_labs absF_lab f ℓ) = some l) :
    (∃ v r, v.Exists n ∧ l = absF_lbl v r ∧ AStep n (f ℓ) (Function.update (f ℓ) v r)) ∨
      ∃ i, l = .E i 0 ∧ f ℓ (.D i) = 0 ∧ f ℓ (.E i) = 3 := by
  obtain ⟨m, g, hg0, hg, hgm, hfil⟩ := l13F_ext_filter hn h0 hstep
  have hG := absF_path_good hn h0 hstep ℓ le_rfl
  have hG0 : absF_Good n (g 0) := by rw [hg0]; exact hG
  unfold nextChange at hl
  rw [← hfil, List.getElem?_append_right le_rfl, Nat.sub_self] at hl
  obtain ⟨k, hk, hkl, hord, hpre⟩ := l13F_first Label.isOrdinary _ l hl
  have hkm : k < m := by simpa [absF_labs] using hk
  have hGg := l13F_good_run hn hG0 hg
  have hlk : absF_lab (g k) (g (k + 1)) = l := by
    rw [← hkl]; simp [absF_labs]
  obtain ⟨v, hv, he, hne⟩ := absF_step_form (hGg k hkm.le).1 (hg k hkm)
  have hav : absF_AV n (g k) v (g (k + 1) v) = true :=
    (absF_bridge hn (hGg k hkm.le).1 (hGg k hkm.le).2.1 hv _).1 (by rw [← he]; exact hg k hkm)
  have hl' : l = absF_lbl v (g (k + 1) v) := by
    rw [← hlk, he, absF_lab_update _ _ _ hne]; simp
  rw [hl'] at hord
  have hsteps : ∀ j < k, AStep n (g j) (g (j + 1)) ∧
      Label.isOrdinary (absF_lab (g j) (g (j + 1))) = false := by
    intro j hj
    refine ⟨hg j (by omega), ?_⟩
    have := hpre j hj
    simpa [absF_labs] using this
  rcases l13F_peel hn k g hG0 hsteps v _ hv hav hord with h1 | ⟨i, rfl, hr, hD, hE⟩
  · left
    refine ⟨v, _, hv, hl', ?_⟩
    rw [← hg0]
    exact (absF_bridge hn hG0.1 hG0.2.1 hv _).2 h1
  · right
    refine ⟨i, by rw [hl', hr]; rfl, by rw [← hg0]; exact hD, by rw [← hg0]; exact hE⟩

theorem l13F_real_eq {n : ℕ} {s s' : Var → ℕ} {v : Var} {r : ℕ} (hv : v.Exists n)
    (hs : IsAssignment n s) (ha : AStep n s (Function.update s v r)) (hs' : IsAssignment n s')
    (hR : LRealizes s s' (absF_lbl v r)) : s' = Function.update s v r := by
  obtain ⟨h1, -, hne, -, -⟩ := (absF_astep_update_iff n s v r).1 ha
  have hr : r < v.numValues := by simpa using (h1 v).1 hv
  have hs'v : s' v < v.numValues := (hs' v).1 hv
  have hsv : s v < v.numValues := (hs v).1 hv
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self]
    have h2 := hR.2
    rw [absF_lbl_var] at h2
    cases w <;> simp only [absF_lbl, Label.Changes, Var.numValues] at h2 hr hs'v hsv <;> omega
  · rw [Function.update_of_ne hw]
    exact hR.1 w (by rw [absF_lbl_var]; exact hw)

/-! ## Lemma 13 -/

theorem lemma_13_proof (n : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → (space n).Sol, (t 0).1 = tau0 n ∧ (space n).IsImprovingSeq (P n).length t ∧
      HasLabels n (P n).length t (P n)) ∧
    ∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (t 0).1 = tau0 n → (space n).IsImprovingSeq ℓ t →
      ∃ L : List Label, HasLabels n ℓ t L ∧
        (L.filter Label.isOrdinary) <+: hatP n ∧
        (∀ σ, (space n).IsImprovingMove (t ℓ) σ → ∃ l, Realizes n (t ℓ).1 σ.1 l ∧
          (nextChange n L = some l ∨ ∃ i, l = .E i 4 ∧ Pending L i)) ∧
        (∀ l σ, nextChange n L = some l → σ ∈ (space n).Nbr (t ℓ) →
          Realizes n (t ℓ).1 σ.1 l → (space n).IsImprovingMove (t ℓ) σ) ∧
        (∀ i, Pending L i → ∃ σ, (space n).IsImprovingMove (t ℓ) σ ∧
          Realizes n (t ℓ).1 σ.1 (.E i 4)) ∧
        (∀ l, nextChange n L = some l →
          (¬ ∃ σ ∈ (space n).Nbr (t ℓ), Realizes n (t ℓ).1 σ.1 l) →
            ∃ i, l = .E i 0 ∧ Pending L i) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht0, htmax, hlab⟩ := (corollary_14_proof n hn).1
    exact ⟨t, ht0, htmax.1, hlab⟩
  · intro ℓ t ht0 hseq
    obtain ⟨hSD1, -, hSD3⟩ := states_determine_tour n hn
    let f : ℕ → Var → ℕ := fun j => statesOf n (t j).1
    have hf0 : f 0 = zeroS := by
      funext v; simp only [f, ht0]; exact hSD3 v
    have hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1)) :=
      fun j hj => (c14_improving_iff n hn _ _).1 (hseq j hj)
    have hG := absF_path_good hn hf0 hstep
    have hGl := hG ℓ le_rfl
    refine ⟨absF_labs absF_lab f ℓ, ⟨by simp [absF_labs], ?_⟩, l13F_prefix hn hf0 hstep, ?_, ?_,
      ?_, ?_⟩
    · intro j l hl
      have hj : j < ℓ := by
        by_contra hj
        rw [List.getElem?_eq_none (by simp [absF_labs]; omega)] at hl
        cases hl
      simp only [absF_labs, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.some.injEq] at hl
      subst hl
      exact (absF_step_lab hn (hG j hj.le) (hstep j hj)).1
    · intro σ hσ
      have ha : AStep n (f ℓ) (statesOf n σ.1) := (c14_improving_iff n hn _ _).1 hσ
      exact ⟨absF_lab (f ℓ) (statesOf n σ.1), (absF_step_lab hn hGl ha).1, l13F_A2 hn hf0 hstep ha⟩
    · intro l σ hl hσ hR
      rcases l13F_next hn hf0 hstep hl with ⟨v, r, hv, rfl, ha⟩ | ⟨i, rfl, hD, hE⟩
      · have hσs : statesOf n σ.1 = Function.update (f ℓ) v r :=
          l13F_real_eq hv hGl.1 ha (hSD1 σ.1 σ.2).1 hR
        rw [c14_improving_iff n hn, hσs]
        exact ha
      · exfalso
        have h2 := hR.2
        have hE' : statesOf n (t ℓ).1 (.E i) = 3 := hE
        simp only [Label.Changes, Label.var] at h2
        omega
    · intro i hi
      rw [l13F_pending_iff hn hf0 hstep] at hi
      obtain ⟨hex, hav⟩ := l13F_pend_av hGl hi.1 hi.2
      have ha := (absF_bridge hn hGl.1 hGl.2.1 hex 4).2 hav
      have hval := c14_astep_valid ha
      refine ⟨c14_sol n hn _ hval, ?_, ?_⟩
      · rw [c14_improving_iff n hn, c14_statesOf_sol]; exact ha
      · unfold Realizes
        rw [c14_statesOf_sol]
        exact absF_lreal hn hGl hex hav
    · intro l hl hno
      rcases l13F_next hn hf0 hstep hl with ⟨v, r, hv, rfl, ha⟩ | ⟨i, rfl, hD, hE⟩
      · exfalso
        apply hno
        have hval := c14_astep_valid ha
        refine ⟨c14_sol n hn _ hval, ?_, ?_⟩
        · exact ((c14_improving_iff n hn _ _).2 (by rw [c14_statesOf_sol]; exact ha)).1
        · unfold Realizes
          rw [c14_statesOf_sol]
          exact absF_lreal hn hGl hv ((absF_bridge hn hGl.1 hGl.2.1 hv r).1 ha)
      · exact ⟨i, rfl, (l13F_pending_iff hn hf0 hstep i).2 ⟨hD, hE⟩⟩

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → (space n).Sol, (t 0).1 = tau0 n ∧ (space n).IsImprovingSeq (P n).length t ∧
      HasLabels n (P n).length t (P n)) ∧
    ∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (t 0).1 = tau0 n → (space n).IsImprovingSeq ℓ t →
      ∃ L : List Label, HasLabels n ℓ t L ∧
        (L.filter Label.isOrdinary) <+: hatP n ∧
        (∀ σ, (space n).IsImprovingMove (t ℓ) σ → ∃ l, Realizes n (t ℓ).1 σ.1 l ∧
          (nextChange n L = some l ∨ ∃ i, l = .E i 4 ∧ Pending L i)) ∧
        (∀ l σ, nextChange n L = some l → σ ∈ (space n).Nbr (t ℓ) →
          Realizes n (t ℓ).1 σ.1 l → (space n).IsImprovingMove (t ℓ) σ) ∧
        (∀ i, Pending L i → ∃ σ, (space n).IsImprovingMove (t ℓ) σ ∧
          Realizes n (t ℓ).1 σ.1 (.E i 4)) ∧
        (∀ l, nextChange n L = some l →
          (¬ ∃ σ ∈ (space n).Nbr (t ℓ), Realizes n (t ℓ).1 σ.1 l) →
            ∃ i, l = .E i 0 ∧ Pending L i) := by
  apply TwoOptAllExp.TSP.lemma_13_proof <;> assumption
