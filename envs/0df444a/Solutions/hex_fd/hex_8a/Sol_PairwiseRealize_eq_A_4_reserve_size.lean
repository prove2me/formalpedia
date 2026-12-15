-- Prove2me | solution 1 for PairwiseRealize.eq_A_4_reserve_size
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:58:18.821304+00:00
-- url     : https://prove2.me/submissions/fd839f14-6e65-4a80-9975-194fd9aa44fd

import Mathlib
import Definitions.hex_e7.hex_95.Def_PairwiseRealize_Reserve

open PairwiseRealize

namespace RSaux

lemma ceilSqrt_le_iff (d c : ℕ) : ceilSqrt d ≤ c ↔ d ≤ c * c := by
  unfold ceilSqrt
  have h1 := Nat.sqrt_le d
  have h2 := Nat.lt_succ_sqrt d
  split_ifs with h
  · constructor
    · intro hc; nlinarith
    · intro hc; by_contra hcon
      have : c + 1 ≤ Nat.sqrt d := by omega
      nlinarith
  · constructor
    · intro hc
      have : (Nat.sqrt d + 1) * (Nat.sqrt d + 1) ≤ c * c := Nat.mul_self_le_mul_self hc
      exact h2.le.trans this
    · intro hc
      by_contra hcon
      have h3 : c ≤ Nat.sqrt d := by omega
      have h4 := Nat.mul_self_le_mul_self h3
      have h5 : Nat.sqrt d * Nat.sqrt d < d := lt_of_le_of_ne h1 h
      omega

lemma le_sq (d : ℕ) : d ≤ ceilSqrt d * ceilSqrt d := (ceilSqrt_le_iff d _).mp le_rfl

lemma cs_mono {d e : ℕ} (h : d ≤ e) : ceilSqrt d ≤ ceilSqrt e :=
  (ceilSqrt_le_iff d _).mpr (h.trans (le_sq e))

lemma cs_one : ceilSqrt 1 = 1 := by
  apply le_antisymm
  · exact (ceilSqrt_le_iff 1 1).mpr (by norm_num)
  · by_contra h
    have h0 : ceilSqrt 1 = 0 := by omega
    have := le_sq 1
    rw [h0] at this
    omega

lemma cs4 (d : ℕ) (hd : 1 ≤ d) : ceilSqrt (4 * d) * ceilSqrt d ≤ 8 * d := by
  have h1 : ceilSqrt (4 * d) ≤ 2 * ceilSqrt d := by
    apply (ceilSqrt_le_iff _ _).mpr
    have := le_sq d
    nlinarith
  have h2 : ceilSqrt d ≤ Nat.sqrt d + 1 :=
    (ceilSqrt_le_iff _ _).mpr (Nat.lt_succ_sqrt d).le
  have h3 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr hd
  have h4 := Nat.sqrt_le d
  have h5 : ceilSqrt d * ceilSqrt d ≤ 4 * d := by
    have : ceilSqrt d ≤ 2 * Nat.sqrt d := by omega
    have := Nat.mul_self_le_mul_self this
    nlinarith
  calc ceilSqrt (4 * d) * ceilSqrt d ≤ 2 * ceilSqrt d * ceilSqrt d :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 8 * d := by nlinarith

lemma clog_half (s : ℕ) (hs : 2 ≤ s) : Nat.clog 2 (s - s / 2) + 1 = Nat.clog 2 s := by
  rw [Nat.clog_of_two_le (by norm_num) hs]
  congr 2
  omega

lemma choose_add_two (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e1 : (a + (b + 1)).choose 2 = (a + b) + (a + b).choose 2 := by
      rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right]
    have e2 : (b + 1).choose 2 = b + b.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [e1, e2, ih]; ring

lemma two_choose_le (n : ℕ) : 2 * n.choose 2 ≤ n * n := by
  rw [Nat.choose_two_right]
  have := Nat.div_mul_le_self (n * (n - 1)) 2
  have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

def I (l : List Node) : ℕ := ((l.filter fun R => !R.leaf).map fun R => R.T * ceilSqrt R.d).sum
def Lf (l : List Node) : ℕ := ((l.filter fun R => R.leaf).map Node.T).sum
def D (l : List Node) : ℕ := (l.map Node.d).sum
def RS (l : List Node) : ℕ := ((l.filter fun R => R.root).map fun R => ceilSqrt R.d).sum
def TC (l : List Node) : ℕ := (l.filter fun R => R.top).length
def NL (l : List Node) : ℕ := (l.filter fun R => R.leaf).length

@[simp] lemma I_nil : I [] = 0 := rfl
@[simp] lemma Lf_nil : Lf [] = 0 := rfl
@[simp] lemma D_nil : D [] = 0 := rfl
@[simp] lemma RS_nil : RS [] = 0 := rfl
@[simp] lemma TC_nil : TC [] = 0 := rfl
@[simp] lemma NL_nil : NL [] = 0 := rfl
@[simp] lemma I_append (l l' : List Node) : I (l ++ l') = I l + I l' := by simp [I]
@[simp] lemma Lf_append (l l' : List Node) : Lf (l ++ l') = Lf l + Lf l' := by simp [Lf]
@[simp] lemma D_append (l l' : List Node) : D (l ++ l') = D l + D l' := by simp [D]
@[simp] lemma RS_append (l l' : List Node) : RS (l ++ l') = RS l + RS l' := by simp [RS]
@[simp] lemma TC_append (l l' : List Node) : TC (l ++ l') = TC l + TC l' := by simp [TC]
@[simp] lemma NL_append (l l' : List Node) : NL (l ++ l') = NL l + NL l' := by simp [NL]
lemma I_cons (R : Node) (l : List Node) :
    I (R :: l) = (if R.leaf then 0 else R.T * ceilSqrt R.d) + I l := by
  cases h : R.leaf <;> simp [I, List.filter_cons, h]
lemma Lf_cons (R : Node) (l : List Node) : Lf (R :: l) = (if R.leaf then R.T else 0) + Lf l := by
  cases h : R.leaf <;> simp [Lf, List.filter_cons, h]
lemma D_cons (R : Node) (l : List Node) : D (R :: l) = R.d + D l := by simp [D]
lemma RS_cons (R : Node) (l : List Node) :
    RS (R :: l) = (if R.root then ceilSqrt R.d else 0) + RS l := by
  cases h : R.root <;> simp [RS, List.filter_cons, h]
lemma TC_cons (R : Node) (l : List Node) : TC (R :: l) = (if R.top then 1 else 0) + TC l := by
  cases h : R.top <;> simp [TC, List.filter_cons, h, add_comm]
lemma NL_cons (R : Node) (l : List Node) : NL (R :: l) = (if R.leaf then 1 else 0) + NL l := by
  cases h : R.leaf <;> simp [NL, List.filter_cons, h, add_comm]

lemma tree (fuel : ℕ) : ∀ (a b T : ℕ) (root top : Bool), 1 ≤ a → 1 ≤ b → a + b ≤ fuel →
    (rectTree fuel a b T root top).length + 1 = 2 * (a * b) ∧
    NL (rectTree fuel a b T root top) = a * b ∧
    D (rectTree fuel a b T root top) ≤ a * b * (1 + Nat.clog 2 a + Nat.clog 2 b) ∧
    I (rectTree fuel a b T root top) + Lf (rectTree fuel a b T root top) ≤
      T * ceilSqrt (a * b) + 2560000 * D (rectTree fuel a b T root top) ∧
    RS (rectTree fuel a b T root top) = (if root then ceilSqrt (a * b) else 0) ∧
    TC (rectTree fuel a b T root top) = (if top then 1 else 0) := by
  induction fuel with
  | zero => intro a b T root top ha hb h; omega
  | succ fuel ih =>
    intro a b T root top ha hb h
    by_cases h1 : a * b ≤ 1
    · have hrt : rectTree (fuel + 1) a b T root top = [⟨a, b, T, root, top⟩] := by
        rw [rectTree, if_pos h1]
      rw [hrt]
      have ha1 : a = 1 := by nlinarith
      have hb1 : b = 1 := by nlinarith
      subst ha1; subst hb1
      cases root <;> cases top <;>
        simp [NL_cons, D_cons, I_cons, Lf_cons, RS_cons, TC_cons, Node.leaf, Node.d, cs_one]
    by_cases h2 : b ≤ a
    · have hrt : rectTree (fuel + 1) a b T root top = ⟨a, b, T, root, top⟩ ::
        (rectTree fuel (a / 2) b (uRad (a * b)) false false ++
          rectTree fuel (a - a / 2) b (uRad (a * b)) false false) := by
        rw [rectTree, if_neg h1, if_pos h2]
      rw [hrt]
      have hab : 2 ≤ a * b := by omega
      have ha2 : 2 ≤ a := by nlinarith
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
        ih (a / 2) b (uRad (a * b)) false false (by omega) hb (by omega)
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ :=
        ih (a - a / 2) b (uRad (a * b)) false false (by omega) hb (by omega)
      have hsum : a / 2 * b + (a - a / 2) * b = a * b := by
        rw [← Nat.add_mul]; congr 1; omega
      have hc1 : Nat.clog 2 (a / 2) ≤ Nat.clog 2 (a - a / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hc2 := clog_half a ha2
      have hu1 : uRad (a * b) * ceilSqrt (a / 2 * b) ≤ 1280000 * (a * b) := by
        have h8 := cs4 (a * b) (by omega)
        have hm : ceilSqrt (a / 2 * b) ≤ ceilSqrt (a * b) := cs_mono (by omega)
        calc uRad (a * b) * ceilSqrt (a / 2 * b) ≤ uRad (a * b) * ceilSqrt (a * b) :=
              Nat.mul_le_mul_left _ hm
          _ = 160000 * (ceilSqrt (4 * (a * b)) * ceilSqrt (a * b)) := by unfold uRad; ring
          _ ≤ 160000 * (8 * (a * b)) := Nat.mul_le_mul_left _ h8
          _ = _ := by ring
      have hu2 : uRad (a * b) * ceilSqrt ((a - a / 2) * b) ≤ 1280000 * (a * b) := by
        have h8 := cs4 (a * b) (by omega)
        have hm : ceilSqrt ((a - a / 2) * b) ≤ ceilSqrt (a * b) := cs_mono (by omega)
        calc uRad (a * b) * ceilSqrt ((a - a / 2) * b) ≤ uRad (a * b) * ceilSqrt (a * b) :=
              Nat.mul_le_mul_left _ hm
          _ = 160000 * (ceilSqrt (4 * (a * b)) * ceilSqrt (a * b)) := by unfold uRad; ring
          _ ≤ 160000 * (8 * (a * b)) := Nat.mul_le_mul_left _ h8
          _ = _ := by ring
      have hd1 : a / 2 * b * (1 + Nat.clog 2 (a / 2) + Nat.clog 2 b) ≤
          a / 2 * b * (Nat.clog 2 a + Nat.clog 2 b) := Nat.mul_le_mul_left _ (by omega)
      have hd2 : (a - a / 2) * b * (1 + Nat.clog 2 (a - a / 2) + Nat.clog 2 b) ≤
          (a - a / 2) * b * (Nat.clog 2 a + Nat.clog 2 b) := Nat.mul_le_mul_left _ (by omega)
      have hexp : a * b * (1 + Nat.clog 2 a + Nat.clog 2 b) = a * b +
          a / 2 * b * (Nat.clog 2 a + Nat.clog 2 b) +
          (a - a / 2) * b * (Nat.clog 2 a + Nat.clog 2 b) := by
        rw [← hsum]; ring
      generalize rectTree fuel (a / 2) b (uRad (a * b)) false false = l1 at *
      generalize rectTree fuel (a - a / 2) b (uRad (a * b)) false false = l2 at *
      have hleaf : (⟨a, b, T, root, top⟩ : Node).leaf = false := by
        unfold Node.leaf Node.d; exact decide_eq_false h1
      simp only [NL_cons, D_cons, I_cons, Lf_cons, RS_cons, TC_cons, hleaf, NL_append, D_append,
        I_append, Lf_append, RS_append, TC_append, List.length_cons, List.length_append,
        Node.d]
      simp only [Bool.false_eq_true, if_false] at e5 e6 f5 f6 ⊢
      refine ⟨by omega, by omega, by linarith, by linarith, by omega, by omega⟩
    · have hrt : rectTree (fuel + 1) a b T root top = ⟨a, b, T, root, top⟩ ::
        (rectTree fuel a (b / 2) (uRad (a * b)) false false ++
          rectTree fuel a (b - b / 2) (uRad (a * b)) false false) := by
        rw [rectTree, if_neg h1, if_neg h2]
      rw [hrt]
      have hab : 2 ≤ a * b := by omega
      have hb2 : 2 ≤ b := by nlinarith
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
        ih a (b / 2) (uRad (a * b)) false false ha (by omega) (by omega)
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ :=
        ih a (b - b / 2) (uRad (a * b)) false false ha (by omega) (by omega)
      have hsum : a * (b / 2) + a * (b - b / 2) = a * b := by
        rw [← Nat.mul_add]; congr 1; omega
      have hc1 : Nat.clog 2 (b / 2) ≤ Nat.clog 2 (b - b / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hc2 := clog_half b hb2
      have hu1 : uRad (a * b) * ceilSqrt (a * (b / 2)) ≤ 1280000 * (a * b) := by
        have h8 := cs4 (a * b) (by omega)
        have hm : ceilSqrt (a * (b / 2)) ≤ ceilSqrt (a * b) := cs_mono (by omega)
        calc uRad (a * b) * ceilSqrt (a * (b / 2)) ≤ uRad (a * b) * ceilSqrt (a * b) :=
              Nat.mul_le_mul_left _ hm
          _ = 160000 * (ceilSqrt (4 * (a * b)) * ceilSqrt (a * b)) := by unfold uRad; ring
          _ ≤ 160000 * (8 * (a * b)) := Nat.mul_le_mul_left _ h8
          _ = _ := by ring
      have hu2 : uRad (a * b) * ceilSqrt (a * (b - b / 2)) ≤ 1280000 * (a * b) := by
        have h8 := cs4 (a * b) (by omega)
        have hm : ceilSqrt (a * (b - b / 2)) ≤ ceilSqrt (a * b) := cs_mono (by omega)
        calc uRad (a * b) * ceilSqrt (a * (b - b / 2)) ≤ uRad (a * b) * ceilSqrt (a * b) :=
              Nat.mul_le_mul_left _ hm
          _ = 160000 * (ceilSqrt (4 * (a * b)) * ceilSqrt (a * b)) := by unfold uRad; ring
          _ ≤ 160000 * (8 * (a * b)) := Nat.mul_le_mul_left _ h8
          _ = _ := by ring
      have hd1 : a * (b / 2) * (1 + Nat.clog 2 a + Nat.clog 2 (b / 2)) ≤
          a * (b / 2) * (Nat.clog 2 a + Nat.clog 2 b) := Nat.mul_le_mul_left _ (by omega)
      have hd2 : a * (b - b / 2) * (1 + Nat.clog 2 a + Nat.clog 2 (b - b / 2)) ≤
          a * (b - b / 2) * (Nat.clog 2 a + Nat.clog 2 b) := Nat.mul_le_mul_left _ (by omega)
      have hexp : a * b * (1 + Nat.clog 2 a + Nat.clog 2 b) = a * b +
          a * (b / 2) * (Nat.clog 2 a + Nat.clog 2 b) +
          a * (b - b / 2) * (Nat.clog 2 a + Nat.clog 2 b) := by
        rw [← hsum]; ring
      generalize rectTree fuel a (b / 2) (uRad (a * b)) false false = l1 at *
      generalize rectTree fuel a (b - b / 2) (uRad (a * b)) false false = l2 at *
      have hleaf : (⟨a, b, T, root, top⟩ : Node).leaf = false := by
        unfold Node.leaf Node.d; exact decide_eq_false h1
      simp only [NL_cons, D_cons, I_cons, Lf_cons, RS_cons, TC_cons, hleaf, NL_append, D_append,
        I_append, Lf_append, RS_append, TC_append, List.length_cons, List.length_append,
        Node.d]
      simp only [Bool.false_eq_true, if_false] at e5 e6 f5 f6 ⊢
      refine ⟨by omega, by omega, by linarith, by linarith, by omega, by omega⟩

def G (T0 fuel s : ℕ) (top : Bool) : List Node :=
  (coordRoots fuel s top).flatMap fun r => rectTree (r.1 + r.2.1) r.1 r.2.1 T0 true r.2.2

lemma forestAux (T0 : ℕ) (fuel : ℕ) : ∀ (s : ℕ) (top : Bool), 1 ≤ s → s ≤ fuel →
    (G T0 fuel s top).length + s = 2 * s.choose 2 + 1 ∧
    NL (G T0 fuel s top) = s.choose 2 ∧
    D (G T0 fuel s top) ≤ s.choose 2 * (2 * Nat.clog 2 s) ∧
    2 * RS (G T0 fuel s top) + 2 ≤ s * Nat.clog 2 s + 2 * s ∧
    I (G T0 fuel s top) + Lf (G T0 fuel s top) ≤
      T0 * RS (G T0 fuel s top) + 2560000 * D (G T0 fuel s top) ∧
    TC (G T0 fuel s top) ≤ (if top then 1 else 0) := by
  induction fuel with
  | zero => intro s top h1 h2; omega
  | succ fuel ih =>
    intro s top hs1 hsf
    by_cases h : s < 2
    · have hG : G T0 (fuel + 1) s top = [] := by
        unfold G; rw [coordRoots, if_pos h]; rfl
      have : s = 1 := by omega
      subst this
      rw [hG]
      simp
    · have hG : G T0 (fuel + 1) s top =
          rectTree (s / 2 + (s - s / 2)) (s / 2) (s - s / 2) T0 true top ++
            (G T0 fuel (s / 2) false ++ G T0 fuel (s - s / 2) false) := by
        unfold G; rw [coordRoots, if_neg h]
        simp [List.flatMap_cons, List.flatMap_append]
      rw [hG]
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ :=
        tree (s / 2 + (s - s / 2)) (s / 2) (s - s / 2) T0 true top (by omega) (by omega) le_rfl
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (s / 2) false (by omega) (by omega)
      obtain ⟨j1, j2, j3, j4, j5, j6⟩ := ih (s - s / 2) false (by omega) (by omega)
      have hc2 := clog_half s (by omega)
      have hc1 : Nat.clog 2 (s / 2) ≤ Nat.clog 2 (s - s / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hch := choose_add_two (s / 2) (s - s / 2)
      have hsab : s / 2 + (s - s / 2) = s := by omega
      rw [hsab] at hch
      have hcs : ceilSqrt (s / 2 * (s - s / 2)) ≤ s - s / 2 :=
        (ceilSqrt_le_iff _ _).mpr (Nat.mul_le_mul_right _ (by omega))
      generalize rectTree (s / 2 + (s - s / 2)) (s / 2) (s - s / 2) T0 true top = lt at *
      generalize G T0 fuel (s / 2) false = F1 at *
      generalize G T0 fuel (s - s / 2) false = F2 at *
      have hb1 : s - s / 2 ≤ s / 2 + 1 := by omega
      have hb0 : s / 2 ≤ s - s / 2 := by omega
      have ha1 : 1 ≤ s / 2 := by omega
      generalize s / 2 = a at *
      generalize hbdef : s - a = b at *
      have hs : s = a + b := by omega
      subst hs
      simp only [↓reduceIte, Bool.false_eq_true] at t5 i6 j6
      rw [← t5] at t4
      simp only [NL_append, D_append, I_append, Lf_append, RS_append, TC_append,
        List.length_append]
      have hD0 : a * b * (1 + Nat.clog 2 a + Nat.clog 2 b) ≤ a * b * (2 * Nat.clog 2 (a + b)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hD1 : a.choose 2 * (2 * Nat.clog 2 a) ≤ a.choose 2 * (2 * Nat.clog 2 (a + b)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hD2 : b.choose 2 * (2 * Nat.clog 2 b) ≤ b.choose 2 * (2 * Nat.clog 2 (a + b)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hR1 : a * Nat.clog 2 a + a ≤ a * Nat.clog 2 (a + b) := by
        have := Nat.mul_le_mul_left a (show Nat.clog 2 a + 1 ≤ Nat.clog 2 (a + b) by omega)
        linarith
      have hR2 : b * Nat.clog 2 b + b = b * Nat.clog 2 (a + b) := by
        rw [← hc2]; ring
      refine ⟨by linarith, by linarith, ?_, ?_, ?_, by omega⟩
      · rw [hch]; linarith
      · linarith
      · linarith

lemma ksum (n : ℕ) (l : List Node) : ((l.filter fun R => !R.leaf).map (kR n)).sum ≤
    C0 * (I l + D l + ell n * l.length + mDim n * ell n * TC l) := by
  induction l with
  | nil => simp
  | cons R l ih =>
    have h1 := Nat.zero_le (C0 * R.d)
    have h2 := Nat.zero_le (C0 * ell n)
    have h3 := Nat.zero_le (C0 * (mDim n * ell n))
    have h4 := Nat.zero_le (C0 * (R.T * ceilSqrt R.d))
    rw [I_cons, D_cons, TC_cons, List.length_cons]
    cases hl : R.leaf <;> cases ht : R.top <;>
      simp only [List.filter_cons, hl, ht, Bool.not_false, Bool.not_true, ↓reduceIte,
        List.map_cons, List.sum_cons, kR, Bool.false_eq_true] <;> linarith

lemma forest_eq (n : ℕ) : forest n = G (6 * tRad n) n n true := rfl

lemma ell_le (n : ℕ) (hn : 1 ≤ n) : (ell n : ℝ) ≤ 4 * Real.log ((n : ℝ) + 1) := by
  unfold ell
  have h1 : 2 ^ (Nat.clog 2 (n + 1)).pred < n + 1 :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpos : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 (n + 1) = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hc] at h1 ⊢
  simp only [Nat.pred_succ] at h1
  have h2 : ((2:ℝ)) ^ c < (n:ℝ) + 1 := by exact_mod_cast h1
  have h3 : Real.log ((2:ℝ) ^ c) < Real.log ((n:ℝ) + 1) := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : Real.log 2 ≤ Real.log ((n:ℝ) + 1) := by
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h5 := Real.log_two_gt_d9
  push_cast
  nlinarith

end RSaux

open RSaux

theorem solution :
    (∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → (reserveSize n : ℝ) ≤ K * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → (forest n).length < 2 * n.choose 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((forest n).filter fun R => R.leaf).length = n.choose 2 ∧
      ((forest n).map Node.d).sum ≤ n.choose 2 * (1 + 2 * Nat.clog 2 n) ∧
      ((((forest n).filter fun R => R.root).map fun R => ceilSqrt R.d).sum : ℝ) ≤
        (n : ℝ) / 2 * (Nat.clog 2 n : ℝ) + n - 1) ∧
    ∀ n : ℕ, 3 ≤ n → 4 * C0 * mDim n * ell n ≤ reserveSize n := by
  refine ⟨⟨((29280000 + 14080020 * C0 : ℕ) : ℝ) * 4, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := forestAux (6 * tRad n) n n true hn le_rfl
    rw [← forest_eq] at f1 f2 f3 f4 f5 f6
    have hk := ksum n (forest n)
    have hell1 : 1 ≤ ell n := Nat.clog_pos (by norm_num) (by omega)
    have hcl : Nat.clog 2 n ≤ ell n := Nat.clog_mono_right 2 (by omega)
    have h2c := two_choose_le n
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have hnn1 : 1 ≤ n * n := by nlinarith
    have hm : mDim n ≤ 3 * (n * n) := by unfold mDim; omega
    have ht : tRad n ≤ 80000 * n := by
      unfold tRad
      have : ceilSqrt (mDim n) ≤ 2 * n := (ceilSqrt_le_iff _ _).mpr (by nlinarith)
      omega
    have hNN : n * n ≤ n * n * ell n := Nat.le_mul_of_pos_right _ hell1
    have hlen : ell n * (forest n).length ≤ n * n * ell n := by
      have : (forest n).length ≤ n * n := by omega
      calc ell n * (forest n).length ≤ ell n * (n * n) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have hD : D (forest n) ≤ n * n * ell n := by
      calc D (forest n) ≤ n.choose 2 * (2 * Nat.clog 2 n) := f3
        _ = (2 * n.choose 2) * Nat.clog 2 n := by ring
        _ ≤ (n * n) * ell n := Nat.mul_le_mul h2c hcl
    have hRS : RS (forest n) ≤ 2 * (n * ell n) := by
      have h1 : n * Nat.clog 2 n ≤ n * ell n := Nat.mul_le_mul_left _ hcl
      have h2 : n ≤ n * ell n := Nat.le_mul_of_pos_right _ hell1
      omega
    have htRS : tRad n * RS (forest n) ≤ 160000 * (n * n * ell n) := by
      calc tRad n * RS (forest n) ≤ (80000 * n) * (2 * (n * ell n)) := Nat.mul_le_mul ht hRS
        _ = _ := by ring
    have hJ : I (forest n) + Lf (forest n) ≤ 3520000 * (n * n * ell n) := by
      have : 6 * tRad n * RS (forest n) = 6 * (tRad n * RS (forest n)) := by ring
      omega
    have hTC : mDim n * ell n * TC (forest n) ≤ 3 * (n * n * ell n) := by
      have h1 : TC (forest n) ≤ 1 := by simpa using f6
      calc mDim n * ell n * TC (forest n) ≤ (3 * (n * n)) * ell n * 1 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) h1
        _ = _ := by ring
    have hk2 : (((forest n).filter fun R => !R.leaf).map (kR n)).sum ≤
        C0 * (3520005 * (n * n * ell n)) := by
      refine hk.trans (Nat.mul_le_mul_left _ ?_)
      omega
    have hnt : n * tRad n ≤ 80000 * (n * n * ell n) := by
      calc n * tRad n ≤ n * (80000 * n) := Nat.mul_le_mul_left _ ht
        _ = 80000 * (n * n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hNN
    have hL : reserveSize n ≤ (29280000 + 14080020 * C0) * (n * n * ell n) := by
      unfold reserveSize
      have e1 : 8 * n * tRad n = 8 * (n * tRad n) := by ring
      have hLf : Lf (forest n) ≤ 3520000 * (n * n * ell n) := by omega
      have hLf' : (((forest n).filter fun R => R.leaf).map Node.T).sum = Lf (forest n) := rfl
      rw [hLf', e1]
      have e2 : (29280000 + 14080020 * C0) * (n * n * ell n) =
          29280000 * (n * n * ell n) + 4 * (C0 * (3520005 * (n * n * ell n))) := by ring
      rw [e2]
      have : tRad n ≤ 80000 * (n * n * ell n) := by omega
      omega
    have hLr : (reserveSize n : ℝ) ≤ ((29280000 + 14080020 * C0 : ℕ) : ℝ) *
        ((n:ℝ) ^ 2 * ell n) := by
      have := (Nat.cast_le (α := ℝ)).mpr hL
      push_cast at this ⊢
      linarith
    have hel := ell_le n hn
    calc (reserveSize n : ℝ) ≤ ((29280000 + 14080020 * C0 : ℕ) : ℝ) * ((n:ℝ) ^ 2 * ell n) := hLr
      _ ≤ ((29280000 + 14080020 * C0 : ℕ) : ℝ) * ((n:ℝ) ^ 2 * (4 * Real.log ((n:ℝ) + 1))) := by
          gcongr
      _ = _ := by ring
  · intro n hn
    obtain ⟨f1, -⟩ := forestAux (6 * tRad n) n n true (by omega) le_rfl
    rw [← forest_eq] at f1
    omega
  · intro n hn
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := forestAux (6 * tRad n) n n true hn le_rfl
    rw [← forest_eq] at f1 f2 f3 f4 f5 f6
    refine ⟨f2, ?_, ?_⟩
    · have : n.choose 2 * (2 * Nat.clog 2 n) ≤ n.choose 2 * (1 + 2 * Nat.clog 2 n) :=
        Nat.mul_le_mul_left _ (by omega)
      exact f3.trans this
    · have h := (Nat.cast_le (α := ℝ)).mpr f4
      have e : ((((forest n).filter fun R => R.root).map fun R => ceilSqrt R.d).sum : ℝ) =
          (RS (forest n) : ℝ) := rfl
      rw [e]
      push_cast at h
      linarith
  · intro n hn
    have hfe : ∃ R0 rest, forest n = R0 :: rest ∧ R0.leaf = false ∧ R0.top = true := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h2 : ¬ (k + 1 < 2) := by omega
      obtain ⟨f, hf⟩ : ∃ f, (k + 1) / 2 + (k + 1 - (k + 1) / 2) = f + 1 :=
        ⟨(k + 1) / 2 + (k + 1 - (k + 1) / 2) - 1, by omega⟩
      have h1 : ¬ ((k + 1) / 2 * (k + 1 - (k + 1) / 2) ≤ 1) := by
        have ha : 1 ≤ (k + 1) / 2 := by omega
        have hb : 2 ≤ k + 1 - (k + 1) / 2 := by omega
        have := Nat.mul_le_mul ha hb
        omega
      unfold forest roots
      rw [coordRoots, if_neg h2]
      simp only [List.flatMap_cons]
      rw [hf, rectTree, if_neg h1]
      split_ifs
      · exact ⟨_, _, rfl, by unfold Node.leaf Node.d; exact decide_eq_false h1, rfl⟩
      · exact ⟨_, _, rfl, by unfold Node.leaf Node.d; exact decide_eq_false h1, rfl⟩
    obtain ⟨R0, rest, hF, hl, ht⟩ := hfe
    unfold reserveSize
    rw [hF]
    simp only [List.filter_cons, hl, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons,
      Bool.false_eq_true]
    have hk : C0 * (mDim n * ell n) ≤ kR n R0 := by
      unfold kR; rw [ht]; simp only [↓reduceIte]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have e : 4 * C0 * mDim n * ell n = 4 * (C0 * (mDim n * ell n)) := by ring
    rw [e]
    omega
