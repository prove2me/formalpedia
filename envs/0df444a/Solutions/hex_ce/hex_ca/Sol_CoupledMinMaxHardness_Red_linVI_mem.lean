-- Prove2me | solution 1 for CoupledMinMaxHardness.Red.linVI_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:51:20.306779+00:00
-- url     : https://prove2.me/submissions/b249814c-9163-45f3-8897-5165906aaa15

import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Theorems.hex_3a.hex_71.Thm_CorrelatedAuctionComplexity_Main_box_fixpoint_eol
import Theorems.hex_db.hex_e8.Thm_ContiguousCake597_Approximate_eol_total
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open scoped Matrix

namespace LMEMSol

/-- clamp to [0,1] -/
def clamp01 (x : ℚ) : ℚ := max 0 (min 1 x)

theorem clamp01_mem (x : ℚ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clamp01_lip (x y : ℚ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  unfold clamp01
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by
      have := min_le_min_left (1:ℚ) h; exact sub_nonpos.mpr (max_le_max_left 0 this)),
      abs_of_nonpos (by linarith)]
    rcases le_total 1 x with h1 | h1 <;> rcases le_total 1 y with h2 | h2 <;>
    rcases le_total 0 x with h3 | h3 <;> rcases le_total 0 y with h4 | h4 <;>
    simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith
  · rw [abs_of_nonneg (by
      have := min_le_min_left (1:ℚ) h; exact sub_nonneg.mpr (max_le_max_left 0 this)),
      abs_of_nonneg (by linarith)]
    rcases le_total 1 x with h1 | h1 <;> rcases le_total 1 y with h2 | h2 <;>
    rcases le_total 0 x with h3 | h3 <;> rcases le_total 0 y with h4 | h4 <;>
    simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith

/-- Per-coordinate estimate: if `z ∈ [0,1]` and the clamped step moves `z` by at most `τ`, then
`g (t - z) ≥ -τ (1 + |g|)` for every `t ∈ [0,1]`. -/
theorem coord_bound (z g τ : ℚ) (t : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hτ : |clamp01 (z - g) - z| ≤ τ) :
    (g : ℝ) * (t - z) ≥ -(τ : ℝ) * (1 + |(g : ℝ)|) := by
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  unfold clamp01 at hτ
  rcases le_total (z - g) 0 with h | h
  · -- clamp = 0
    rw [min_eq_right (by linarith), max_eq_left h, zero_sub, abs_neg, abs_of_nonneg hz0] at hτ
    have hg : 0 ≤ g := by linarith
    have hgR : (0:ℝ) ≤ g := by exact_mod_cast hg
    have hzτ : (z:ℝ) ≤ τ := by exact_mod_cast hτ
    have hτR : (0:ℝ) ≤ τ := by exact_mod_cast hτ0
    rw [abs_of_nonneg hgR]
    nlinarith [mul_le_mul_of_nonneg_left hzτ hgR]
  · rcases le_total (z - g) 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h] at hτ
      have : |g| ≤ τ := by rw [show z - g - z = -g by ring, abs_neg] at hτ; exact hτ
      have hgR : |(g:ℝ)| ≤ τ := by exact_mod_cast this
      have h1 : |(g : ℝ) * (t - z)| ≤ τ := by
        rw [abs_mul]
        have : |t - (z:ℝ)| ≤ 1 := by
          have a1 : (z:ℝ) ≤ 1 := by exact_mod_cast hz1
          have a2 : (0:ℝ) ≤ z := by exact_mod_cast hz0
          rw [abs_le]; constructor <;> linarith
        calc |(g:ℝ)| * |t - z| ≤ τ * 1 := mul_le_mul hgR this (abs_nonneg _) ((abs_nonneg _).trans hgR)
          _ = τ := by ring
      have := neg_abs_le ((g : ℝ) * (t - z))
      have hτR : (0:ℝ) ≤ τ := by exact_mod_cast hτ0
      nlinarith [abs_nonneg (g:ℝ)]
    · rw [min_eq_left h', max_eq_right (by norm_num : (0:ℚ) ≤ 1)] at hτ
      have hg : g ≤ 0 := by linarith
      have hgR : (g:ℝ) ≤ 0 := by exact_mod_cast hg
      have h1z : 1 - z ≤ τ := by rw [abs_of_nonneg (by linarith)] at hτ; exact hτ
      have h1zR : (1:ℝ) - z ≤ τ := by exact_mod_cast h1z
      have hτR : (0:ℝ) ≤ τ := by exact_mod_cast hτ0
      rw [abs_of_nonpos hgR]
      have hz1R : (z:ℝ) ≤ 1 := by exact_mod_cast hz1
      -- g (t - z) = (-g)(z - t) ≥ (-g)(z - 1) ≥ -(-g) τ
      nlinarith [mul_le_mul_of_nonneg_left h1zR (neg_nonneg.mpr hgR),
        mul_le_mul_of_nonneg_left ht1 (neg_nonneg.mpr hgR)]

open CoupledMinMaxHardness in
theorem g_bound (I : LinVIInst) (hI : I.Valid) (z : Fin I.d → ℚ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (i : Fin I.d) : |∑ j, I.D i j * z j + I.c i| ≤ (I.d : ℚ) + 1 := by
  have h1 : |∑ j, I.D i j * z j| ≤ I.d := by
    calc |∑ j, I.D i j * z j| ≤ ∑ j, |I.D i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin I.d, (1 : ℚ) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          have hD := hI.1 i j
          have h1 : |I.D i j| ≤ 1 := abs_le.mpr ⟨hD.1, hD.2⟩
          have h2 : |z j| ≤ 1 := abs_le.mpr ⟨by linarith [(hz j).1], (hz j).2⟩
          nlinarith [abs_nonneg (I.D i j), abs_nonneg (z j)]
      _ = I.d := by simp
  have h2 : |I.c i| ≤ 1 := abs_le.mpr ⟨(hI.2 i).1, (hI.2 i).2⟩
  calc _ ≤ |∑ j, I.D i j * z j| + |I.c i| := abs_add_le _ _
    _ ≤ _ := by linarith

open CoupledMinMaxHardness in
theorem vi_of_fix (I : LinVIInst) (hI : I.Valid) (z : Fin I.d → ℚ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (τ : ℚ) (hτ0 : 0 ≤ τ)
    (hfix : ∀ i, |clamp01 (z i - (∑ j, I.D i j * z j + I.c i)) - z i| ≤ τ)
    (ρ : ℝ) (hρ : (I.d : ℝ) * τ * ((I.d : ℝ) + 2) ≤ ρ) :
    IsLinVISol I.Dm (ratPt I.c) ρ (ratPt z) := by
  constructor
  · constructor
    · intro i; simp only [Pi.zero_apply, ratPt]; exact_mod_cast (hz i).1
    · intro i; simp only [Pi.one_apply, ratPt]; exact_mod_cast (hz i).2
  intro z' hz'
  have hg : ∀ i, (I.Dm *ᵥ ratPt z + ratPt I.c) i = ((∑ j, I.D i j * z j + I.c i : ℚ) : ℝ) := by
    intro i
    simp [Matrix.mulVec, dotProduct, LinVIInst.Dm, ratPt]
  unfold dot
  have hterm : ∀ i, (I.Dm *ᵥ ratPt z + ratPt I.c) i * (z' - ratPt z) i ≥ -(τ : ℝ) * ((I.d:ℝ) + 2) := by
    intro i
    rw [hg i]
    have hz'i : 0 ≤ z' i ∧ z' i ≤ 1 := ⟨hz'.1 i, hz'.2 i⟩
    have hc := coord_bound (z i) (∑ j, I.D i j * z j + I.c i) τ (z' i) (hz i).1 (hz i).2
      hz'i.1 hz'i.2 (hfix i)
    have hgb := g_bound I hI z hz i
    have hgbR : |((∑ j, I.D i j * z j + I.c i : ℚ) : ℝ)| ≤ (I.d : ℝ) + 1 := by
      rw [← Rat.cast_abs]; exact_mod_cast hgb
    have hτR : (0:ℝ) ≤ τ := by exact_mod_cast hτ0
    simp only [Pi.sub_apply, ratPt]
    nlinarith [mul_le_mul_of_nonneg_left hgbR hτR]
  calc (∑ i, (I.Dm *ᵥ ratPt z + ratPt I.c) i * (z' - ratPt z) i)
      ≥ ∑ _i : Fin I.d, (-(τ : ℝ) * ((I.d:ℝ) + 2)) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = -((I.d : ℝ) * τ * ((I.d : ℝ) + 2)) := by simp; ring
    _ ≥ -ρ := by linarith

end LMEMSol


namespace LMEMSol

open Turing.MultiTapeTM (frame unframe dropFrame ofBits unframe_frame_append dropFrame_frame_append)

/-- Skip one rational in the paper's code (sign bit, framed numerator, framed denominator). -/
def skipRat (w : List Bool) : List Bool := dropFrame (dropFrame w.tail)

/-- Read the rational at the start of `w`. -/
def ratAt (w : List Bool) : ℚ :=
  (if w.headD false then -((ofBits (unframe w.tail) : ℕ) : ℚ)
    else ((ofBits (unframe w.tail) : ℕ) : ℚ)) / ((ofBits (unframe (dropFrame w.tail)) : ℕ) : ℚ)

/-- Skip `p.2` rationals. -/
def skipRats (p : List Bool × ℕ) : List Bool := skipRat^[p.2] p.1

/-- Skip one row (a vector of `d` rationals with its length header). -/
def skipRow (d : ℕ) (w : List Bool) : List Bool := skipRats (dropFrame w, d)

/-- The dimension, capped by the input length. -/
def dimOf (s : List Bool) : ℕ := min s.length (ofBits (unframe s))

/-- Start of row `p.2` (row `d` is the vector `c`). -/
def rowStart (p : List Bool × ℕ) : List Bool :=
  (skipRow (dimOf p.1))^[p.2] (dropFrame (dropFrame p.1))

/-- Entry `j` of row `i`. -/
def entry (s : List Bool) (i j : ℕ) : ℚ := ratAt (skipRats (dropFrame (rowStart (s, i)), j))

/-- Row `p.2` as a list. -/
def rowL (p : List Bool × ℕ) : List ℚ := (List.range (dimOf p.1)).map (entry p.1 p.2)

/-- The affine field `(Dz + c)_i`. -/
def gL (s : List Bool) (z : List ℚ) (i : ℕ) : ℚ :=
  (((rowL (s, i)).zip z).map (fun q => q.1 * q.2)).sum + (rowL (s, dimOf s)).getD i 0

/-- The projected-gradient map `T(z) = clamp(z - (Dz + c))`. -/
def Tm (s : List Bool) (z : List ℚ) : List ℚ :=
  (List.range (dimOf s)).map (fun i => clamp01 (z.getD i 0 - gL s z i))

/-! ### Correctness on codes -/

theorem encNat_eq (n : ℕ) : CoupledMinMaxHardness.encNat n = frame n.bits := rfl

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h; simp [ofBits]
    · rw [Nat.bits_append_bit n b (fun hn => by
        by_contra hb; exact h ⟨hn, by simpa using hb⟩)]
      simp only [ofBits, List.foldr_cons] at ih ⊢
      rw [ih]

theorem num_cast (q : ℚ) :
    (if decide (q.num < 0) then -((q.num.natAbs : ℕ) : ℚ) else ((q.num.natAbs : ℕ) : ℚ)) =
      (q.num : ℚ) := by
  rw [Nat.cast_natAbs]
  by_cases h : q.num < 0
  · have h' : (q.num : ℚ) < 0 := by exact_mod_cast h
    simp only [h, decide_true, if_true, abs_of_neg h]; push_cast; ring
  · have h' : (0 : ℚ) ≤ q.num := by exact_mod_cast not_lt.mp h
    simp only [h, decide_false, Bool.false_eq_true, if_false, abs_of_nonneg (not_lt.mp h)]

theorem encRat_eq (q : ℚ) (r : List Bool) :
    CoupledMinMaxHardness.encRat q ++ r =
      decide (q.num < 0) :: (frame q.num.natAbs.bits ++ (frame q.den.bits ++ r)) := by
  simp [CoupledMinMaxHardness.encRat, CoupledMinMaxHardness.encInt, encNat_eq]

theorem ratAt_encRat (q : ℚ) (r : List Bool) : ratAt (CoupledMinMaxHardness.encRat q ++ r) = q := by
  rw [encRat_eq]
  simp only [ratAt, List.headD_cons, List.tail_cons, unframe_frame_append, dropFrame_frame_append,
    ofBits_bits]
  rw [num_cast]; exact Rat.num_div_den q

theorem skipRat_encRat (q : ℚ) (r : List Bool) : skipRat (CoupledMinMaxHardness.encRat q ++ r) = r := by
  rw [encRat_eq]
  simp only [skipRat, List.tail_cons, dropFrame_frame_append]

theorem skipRats_flat (l : List ℚ) (r : List Bool) (j : ℕ) (hj : j ≤ l.length) :
    skipRats (l.flatMap CoupledMinMaxHardness.encRat ++ r, j) =
      (l.drop j).flatMap CoupledMinMaxHardness.encRat ++ r := by
  induction l generalizing j with
  | nil => simp at hj; subst hj; simp [skipRats]
  | cons a l ih =>
    cases j with
    | zero => simp [skipRats]
    | succ j =>
      simp only [skipRats, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
      rw [skipRat_encRat]
      exact ih j (by simpa using hj)

theorem ratAt_flat (l : List ℚ) (r : List Bool) (j : ℕ) (hj : j < l.length) :
    ratAt (skipRats (l.flatMap CoupledMinMaxHardness.encRat ++ r, j)) = l[j] := by
  rw [skipRats_flat l r j hj.le, List.drop_eq_getElem_cons hj, List.flatMap_cons,
    List.append_assoc, ratAt_encRat]

theorem encVec_eq {d : ℕ} (v : Fin d → ℚ) (r : List Bool) :
    CoupledMinMaxHardness.encVec v ++ r =
      frame d.bits ++ ((List.ofFn v).flatMap CoupledMinMaxHardness.encRat ++ r) := by
  simp [CoupledMinMaxHardness.encVec, CoupledMinMaxHardness.encList, encNat_eq]

theorem skipRow_encVec {d : ℕ} (v : Fin d → ℚ) (r : List Bool) :
    skipRow d (CoupledMinMaxHardness.encVec v ++ r) = r := by
  rw [encVec_eq]
  simp only [skipRow, dropFrame_frame_append]
  rw [skipRats_flat _ _ _ (by simp), List.drop_eq_nil_of_le (by simp)]
  simp

theorem entry_encVec {d : ℕ} (v : Fin d → ℚ) (r : List Bool) (j : ℕ) (hj : j < d) :
    ratAt (skipRats (dropFrame (CoupledMinMaxHardness.encVec v ++ r), j)) = v ⟨j, hj⟩ := by
  rw [encVec_eq, dropFrame_frame_append, ratAt_flat _ _ _ (by simpa using hj)]
  simp

theorem length_le_flatMap {α : Type} (f : α → List Bool) (hf : ∀ a, f a ≠ []) (l : List α) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_of_ne_nil (hf a)
    omega

theorem encRat_ne_nil (q : ℚ) : CoupledMinMaxHardness.encRat q ≠ [] := by
  simp [CoupledMinMaxHardness.encRat, CoupledMinMaxHardness.encInt]

open CoupledMinMaxHardness in
theorem enc_eq (I : LinVIInst) :
    I.enc = frame I.d.bits ++ (frame I.d.bits ++
      ((List.ofFn I.D).flatMap (fun r => encVec r) ++ encVec I.c)) := by
  simp [LinVIInst.enc, encMat, encList, encNat_eq]

open CoupledMinMaxHardness in
theorem dimOf_enc (I : LinVIInst) : dimOf I.enc = I.d := by
  unfold dimOf
  have h1 : ofBits (unframe I.enc) = I.d := by rw [enc_eq, unframe_frame_append, ofBits_bits]
  rw [h1]
  apply min_eq_right
  have h2 : I.d ≤ ((List.ofFn I.c).flatMap encRat).length := by
    have := length_le_flatMap _ encRat_ne_nil (List.ofFn I.c)
    rwa [List.length_ofFn] at this
  rw [enc_eq]; unfold encVec encList; simp only [List.length_append]; omega

open CoupledMinMaxHardness in
theorem skipRows (d : ℕ) (vs : List (Fin d → ℚ)) (r : List Bool) (i : ℕ)
    (hi : i ≤ vs.length) :
    (skipRow d)^[i] (vs.flatMap (fun v => encVec v) ++ r) =
      (vs.drop i).flatMap (fun v => encVec v) ++ r := by
  induction vs generalizing i with
  | nil => simp at hi; subst hi; simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
      rw [skipRow_encVec]
      exact ih i (by simpa using hi)

open CoupledMinMaxHardness in
theorem rowStart_enc (I : LinVIInst) (i : ℕ) (hi : i ≤ I.d) :
    rowStart (I.enc, i) =
      ((List.ofFn I.D).drop i).flatMap (fun v => encVec v) ++ encVec I.c := by
  unfold rowStart
  rw [dimOf_enc]
  conv_lhs => rw [enc_eq, dropFrame_frame_append, dropFrame_frame_append]
  rw [skipRows _ _ _ _ (by simpa using hi)]

open CoupledMinMaxHardness in
theorem entry_row (I : LinVIInst) (i j : ℕ) (hi : i < I.d) (hj : j < I.d) :
    entry I.enc i j = I.D ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold entry
  rw [rowStart_enc I i hi.le, List.drop_eq_getElem_cons (by simpa using hi), List.flatMap_cons,
    List.append_assoc, entry_encVec _ _ _ hj]
  simp

open CoupledMinMaxHardness in
theorem entry_c (I : LinVIInst) (j : ℕ) (hj : j < I.d) :
    entry I.enc I.d j = I.c ⟨j, hj⟩ := by
  unfold entry
  rw [rowStart_enc I I.d le_rfl, List.drop_eq_nil_of_le (by simp)]
  simp only [List.flatMap_nil, List.nil_append]
  have := entry_encVec I.c [] j hj
  simpa using this

end LMEMSol


namespace LMEMSol

open Turing.MultiTapeTM (frame unframe dropFrame ofBits)

/-- The answer: the paper's code of the list `z`. -/
def ansF (z : List ℚ) : List Bool :=
  CoupledMinMaxHardness.encList CoupledMinMaxHardness.encRat z

/-- Polynomial for the grid size. -/
def polyA (d : ℕ) : ℕ := (d + 1) * (d * (2 * (d + 1) * (d + 2) + 2))

/-- Grid size. -/
def MFn (N : ℕ) (s : List Bool) : ℕ :=
  N * (polyA (dimOf s) * (dimOf s * (dimOf s + 2)) + 1)

theorem sum_zip (d : ℕ) (a : Fin d → ℚ) (z : List ℚ) (hz : z.length = d) :
    (((List.ofFn a).zip z).map (fun q => q.1 * q.2)).sum = ∑ j : Fin d, a j * z.getD j 0 := by
  have : ((List.ofFn a).zip z).map (fun q => q.1 * q.2) = List.ofFn (fun j : Fin d => a j * z.getD j 0) := by
    apply List.ext_getElem
    · simp [hz]
    · intro n h1 h2
      have hn : n < d := by simpa using h2
      simp [List.getElem_zip, List.getElem?_eq_getElem (show n < z.length by omega)]
  rw [this, List.sum_ofFn]

open CoupledMinMaxHardness in
theorem rowL_D (I : LinVIInst) (i : ℕ) (hi : i < I.d) :
    rowL (I.enc, i) = List.ofFn (I.D ⟨i, hi⟩) := by
  apply List.ext_getElem
  · simp [rowL, dimOf_enc]
  · intro n h1 h2
    have hn : n < I.d := by simpa using h2
    simp only [rowL, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact entry_row I i n hi hn

open CoupledMinMaxHardness in
theorem rowL_c (I : LinVIInst) : rowL (I.enc, I.d) = List.ofFn I.c := by
  apply List.ext_getElem
  · simp [rowL, dimOf_enc]
  · intro n h1 h2
    have hn : n < I.d := by simpa using h2
    simp only [rowL, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact entry_c I n hn

open CoupledMinMaxHardness in
theorem gL_eq (I : LinVIInst) (z : List ℚ) (hz : z.length = I.d) (i : ℕ) (hi : i < I.d) :
    gL I.enc z i = ∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z.getD j 0 + I.c ⟨i, hi⟩ := by
  unfold gL
  rw [rowL_D I i hi, sum_zip _ _ _ hz, dimOf_enc, rowL_c]
  simp [hi]

theorem Tm_getD (s : List Bool) (z : List ℚ) (i : ℕ) (hi : i < dimOf s) :
    (Tm s z).getD i 0 = clamp01 (z.getD i 0 - gL s z i) := by
  unfold Tm
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

open CoupledMinMaxHardness in
theorem lip (I : LinVIInst) (hI : I.Valid) (z z' : List ℚ) (hz : z.length = I.d)
    (hz' : z'.length = I.d) (δ : ℚ) (hδ : 0 ≤ δ) (hzz : ∀ i < I.d, |z.getD i 0 - z'.getD i 0| ≤ δ)
    (i : ℕ) (hi : i < I.d) :
    |(Tm I.enc z).getD i 0 - (Tm I.enc z').getD i 0| ≤ (1 + (I.d : ℚ)) * δ := by
  rw [Tm_getD _ _ _ (by rw [dimOf_enc]; exact hi), Tm_getD _ _ _ (by rw [dimOf_enc]; exact hi),
    gL_eq I z hz i hi, gL_eq I z' hz' i hi]
  refine (clamp01_lip _ _).trans ?_
  have hsum : |∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z.getD j 0 - ∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z'.getD j 0|
      ≤ I.d * δ := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j : Fin I.d, |I.D ⟨i, hi⟩ j * z.getD j 0 - I.D ⟨i, hi⟩ j * z'.getD j 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin I.d, δ := by
          apply Finset.sum_le_sum; intro j _
          rw [← mul_sub, abs_mul]
          have h1 : |I.D ⟨i, hi⟩ j| ≤ 1 := abs_le.mpr ⟨(hI.1 _ j).1, (hI.1 _ j).2⟩
          have h2 := hzz j j.2
          nlinarith [abs_nonneg (I.D ⟨i, hi⟩ j), abs_nonneg (z.getD j 0 - z'.getD j 0)]
      _ = I.d * δ := by simp
  have h3 := hzz i hi
  calc _ = |(z.getD i 0 - z'.getD i 0) - (∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z.getD j 0 -
        ∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z'.getD j 0)| := by congr 1; ring
    _ ≤ |z.getD i 0 - z'.getD i 0| + |∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z.getD j 0 -
        ∑ j : Fin I.d, I.D ⟨i, hi⟩ j * z'.getD j 0| := abs_sub _ _
    _ ≤ _ := by linarith

theorem ofFn_getD (z : List ℚ) (d : ℕ) (hz : z.length = d) :
    List.ofFn (fun j : Fin d => z.getD j 0) = z := by
  apply List.ext_getElem
  · simp [hz]
  · intro n h1 h2
    simp [List.getElem?_eq_getElem h2]

theorem final_bound (d N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρN : 1 ≤ ρ * N) :
    (d : ℝ) * (((((d : ℚ) + 1) * ((d : ℚ) * (2 * ((d : ℚ) + 1) * (1 + (1 + (d : ℚ))) + 2)) /
      ((N * (polyA d * (d * (d + 2)) + 1) : ℕ) : ℚ)) : ℚ) : ℝ) * ((d : ℝ) + 2) ≤ ρ := by
  have hA : ((((d : ℚ) + 1) * ((d : ℚ) * (2 * ((d : ℚ) + 1) * (1 + (1 + (d : ℚ))) + 2)) : ℚ) : ℝ)
      = (polyA d : ℝ) := by
    unfold polyA; push_cast; ring
  push_cast
  rw [show ((d : ℝ) + 1) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * (1 + (1 + (d : ℝ))) + 2)) = (polyA d : ℝ) by
    unfold polyA; push_cast; ring]
  set X : ℝ := (polyA d : ℝ) * ((d : ℝ) * ((d : ℝ) + 2)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) * (X + 1) := by positivity
  have hρ0 : 0 < ρ := by
    by_contra h; rw [not_lt] at h; nlinarith
  calc (d : ℝ) * ((polyA d : ℝ) / ((N : ℝ) * ((polyA d : ℝ) * ((d : ℝ) * ((d : ℝ) + 2)) + 1)))
        * ((d : ℝ) + 2) = X / ((N : ℝ) * (X + 1)) := by rw [hX]; field_simp
    _ ≤ 1 / N := by
        rw [div_le_div_iff₀ hden (by positivity)]; nlinarith
    _ ≤ ρ := by rw [div_le_iff₀ (by positivity)]; linarith

open CoupledMinMaxHardness in
theorem spec (ρ : ℝ) (N : ℕ) (hN : 1 ≤ N) (hρN : 1 ≤ ρ * N) (s : List Bool) (hs : (linVI ρ).valid s) :
    1 ≤ MFn N s ∧ 0 ≤ (1 + (dimOf s : ℚ)) ∧
      (∀ z : List ℚ, z.length = dimOf s → (∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        ∀ i < dimOf s, 0 ≤ (Tm s z).getD i 0 ∧ (Tm s z).getD i 0 ≤ 1) ∧
      (∀ z z' : List ℚ, z.length = dimOf s → z'.length = dimOf s →
        (∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dimOf s, 0 ≤ z'.getD i 0 ∧ z'.getD i 0 ≤ 1) →
        ∀ δ : ℚ, 0 ≤ δ → (∀ i < dimOf s, |z.getD i 0 - z'.getD i 0| ≤ δ) →
          ∀ i < dimOf s, |(Tm s z).getD i 0 - (Tm s z').getD i 0| ≤ (1 + (dimOf s : ℚ)) * δ) ∧
      (∀ z : List ℚ, z.length = dimOf s → (∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dimOf s, |(Tm s z).getD i 0 - z.getD i 0| ≤
          ((dimOf s : ℚ) + 1) * ((dimOf s : ℚ) * (2 * ((dimOf s : ℚ) + 1) * (1 + (1 + (dimOf s : ℚ)))
            + 2)) / (MFn N s : ℚ)) →
        (linVI ρ).answer s (ansF z)) := by
  obtain ⟨I, rfl, hI⟩ := hs
  refine ⟨?_, by positivity, ?_, ?_, ?_⟩
  · unfold MFn; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro z _ _ i hi
    rw [Tm_getD _ _ _ hi]; exact clamp01_mem _
  · intro z z' hz hz' _ _ δ hδ hzz i hi
    rw [dimOf_enc] at hz hz' hi hzz ⊢
    exact lip I hI z z' hz hz' δ hδ hzz i hi
  · intro z hz hcube hfix
    unfold MFn at hfix
    rw [dimOf_enc] at hz hcube hfix
    refine ⟨I, rfl, hI, fun j => z.getD j 0, ?_, ?_⟩
    · unfold ansF encVec; rw [ofFn_getD z I.d hz]
    · refine vi_of_fix I hI (fun j => z.getD j 0) (fun j => hcube j j.2)
        ((((I.d : ℚ) + 1) * ((I.d : ℚ) * (2 * ((I.d : ℚ) + 1) * (1 + (1 + (I.d : ℚ))) + 2)) /
          ((N * (polyA I.d * (I.d * (I.d + 2)) + 1) : ℕ) : ℚ))) (by positivity) ?_ ρ ?_
      · intro j
        have := hfix j j.2
        rw [Tm_getD _ _ _ (by rw [dimOf_enc]; exact j.2), gL_eq I z hz j j.2] at this
        exact this
      · exact final_bound I.d N hN ρ hρN
end LMEMSol


namespace LMEMSol

open Turing.MultiTapeTM

theorem length_dropFrame : ∀ w : List Bool, (dropFrame w).length ≤ w.length
  | true :: _ :: v => by
    have := length_dropFrame v
    simp only [dropFrame, List.length_cons]; omega
  | false :: v => by simp [dropFrame]
  | [] => by simp [dropFrame]
  | [true] => by simp [dropFrame]

theorem length_skipRat (w : List Bool) : (skipRat w).length ≤ w.length := by
  unfold skipRat
  have h1 := length_dropFrame w.tail
  have h2 := length_dropFrame (dropFrame w.tail)
  have h3 : w.tail.length ≤ w.length := by simp
  omega

theorem length_skipRats (w : List Bool) (k : ℕ) : (skipRat^[k] w).length ≤ w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (length_skipRat _).trans ih

theorem length_skipRow (d : ℕ) (w : List Bool) : (skipRow d w).length ≤ w.length := by
  unfold skipRow skipRats
  exact (length_skipRats _ _).trans (length_dropFrame w)

theorem length_skipRows (d : ℕ) (w : List Bool) (k : ℕ) : ((skipRow d)^[k] w).length ≤ w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (length_skipRow _ _).trans ih

namespace P

theorem tailP : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits := by
  have h := ComputableInPolyTime.bitsDropWithInput (input := encBits) (list := fun w => w)
    (count := fun _ => 1) ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  simpa only [List.drop_one] using h

theorem skipRatP : ComputableInPolyTime skipRat encBits encBits :=
  ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp tailP)

theorem ratAtP : ComputableInPolyTime ratAt encBits Encoding.encRat := by
  have hs : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    ComputableInPolyTime.headD false
  have hn : ComputableInPolyTime (fun w : List Bool => ((ofBits (unframe w.tail) : ℕ) : ℚ))
      encBits Encoding.encRat :=
    ComputableInPolyTime.rat_natCast' (ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.unframe.comp tailP))
  have hd : ComputableInPolyTime (fun w : List Bool => ((ofBits (unframe (dropFrame w.tail)) : ℕ) : ℚ))
      encBits Encoding.encRat :=
    ComputableInPolyTime.rat_natCast' (ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp tailP)))
  have hi := ComputableInPolyTime.ite hs (ComputableInPolyTime.rat_neg' hn) hn
  exact ComputableInPolyTime.rat_div' hi hd

theorem skipRatsP : ComputableInPolyTime skipRats (encPair encBits encUnary) encBits := by
  have h := ComputableInPolyTime.iterate (encIn := encPair encBits encUnary) (encState := encBits)
    (count := fun p : List Bool × ℕ => p.2) (init := fun p => p.1) (step := skipRat)
    (ComputableInPolyTime.snd encBits encUnary) (ComputableInPolyTime.fst encBits encUnary)
    skipRatP (bound := fun p => (encPair encBits encUnary p).length) PolyBounded.self
    (fun p i _ => (length_skipRats p.1 i).trans (length_le_encPair_left encBits encUnary p))
  exact h

theorem skipRowP : ComputableInPolyTime (fun p : ℕ × List Bool => skipRow p.1 p.2)
    (encPair encUnary encBits) encBits :=
  skipRatsP.comp ((ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.snd encUnary encBits)).prod
    (ComputableInPolyTime.fst encUnary encBits))

theorem dimOfP : ComputableInPolyTime dimOf encBits encUnary :=
  ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.length_bits
    (ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.unframe)

theorem rowStartP : ComputableInPolyTime rowStart (encPair encBits encUnary) encBits := by
  have h := ComputableInPolyTime.iterateWith (encIn := encPair encBits encUnary) (encState := encBits)
    (encPar := encUnary) (par := fun p : List Bool × ℕ => dimOf p.1) (count := fun p => p.2)
    (init := fun p => dropFrame (dropFrame p.1)) (step := skipRow)
    (dimOfP.comp (ComputableInPolyTime.fst encBits encUnary))
    (ComputableInPolyTime.snd encBits encUnary)
    (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp
      (ComputableInPolyTime.fst encBits encUnary)))
    skipRowP (bound := fun p => (encPair encBits encUnary p).length) PolyBounded.self
    (fun p i _ => by
      refine (length_skipRows _ _ i).trans ?_
      refine (length_dropFrame _).trans ((length_dropFrame _).trans ?_)
      exact length_le_encPair_left encBits encUnary p)
  exact h

theorem entryP : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => entry q.1.1 q.1.2 q.2)
    (encPair (encPair encBits encUnary) encUnary) Encoding.encRat := by
  have h1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => rowStart q.1)
      (encPair (encPair encBits encUnary) encUnary) encBits :=
    rowStartP.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary)
  have h2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => skipRats (dropFrame (rowStart q.1), q.2))
      (encPair (encPair encBits encUnary) encUnary) encBits :=
    skipRatsP.comp ((ComputableInPolyTime.dropFrame.comp h1).prod
      (ComputableInPolyTime.snd (encPair encBits encUnary) encUnary))
  exact ratAtP.comp h2

theorem rowLP : ComputableInPolyTime rowL (encPair encBits encUnary) (encList Encoding.encRat) := by
  have hl : ComputableInPolyTime (fun p : List Bool × ℕ => List.range (dimOf p.1))
      (encPair encBits encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp (dimOfP.comp (ComputableInPolyTime.fst encBits encUnary))
  have h := ComputableInPolyTime.mapWithInput (f := fun p : List Bool × ℕ => entry p.1 p.2) hl entryP
  exact h

abbrev encX := encPair (encPair encBits (encList Encoding.encRat)) encUnary

theorem TmP : ComputableInPolyTime (fun p : List Bool × List ℚ => Tm p.1 p.2)
    (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat) := by
  have hq := ComputableInPolyTime.fst (encPair encBits (encList Encoding.encRat)) encUnary
  have hS : ComputableInPolyTime (fun x : (List Bool × List ℚ) × ℕ => x.1.1) encX encBits :=
    (ComputableInPolyTime.fst encBits (encList Encoding.encRat)).comp hq
  have hZ : ComputableInPolyTime (fun x : (List Bool × List ℚ) × ℕ => x.1.2) encX
      (encList Encoding.encRat) :=
    (ComputableInPolyTime.snd encBits (encList Encoding.encRat)).comp hq
  have hI : ComputableInPolyTime (fun x : (List Bool × List ℚ) × ℕ => x.2) encX encUnary :=
    ComputableInPolyTime.snd (encPair encBits (encList Encoding.encRat)) encUnary
  have hrow : ComputableInPolyTime (fun x : (List Bool × List ℚ) × ℕ => rowL (x.1.1, x.2)) encX
      (encList Encoding.encRat) := rowLP.comp (hS.prod hI)
  have hzip : ComputableInPolyTime (fun x : (List Bool × List ℚ) × ℕ => (rowL (x.1.1, x.2)).zip x.1.2)
      encX (encList (encPair Encoding.encRat Encoding.encRat)) :=
    (ComputableInPolyTime.zip Encoding.encRat Encoding.encRat).comp (hrow.prod hZ)
  have hmul : ComputableInPolyTime
      (fun x : (List Bool × List ℚ) × ℕ => ((rowL (x.1.1, x.2)).zip x.1.2).map (fun q => q.1 * q.2))
      encX (encList Encoding.encRat) :=
    (ComputableInPolyTime.map ComputableInPolyTime.rat_mul).comp hzip
  have hsum := ComputableInPolyTime.rat_sum' hmul
  have hcv : ComputableInPolyTime (fun x : (List Bool × List ℚ) × ℕ => rowL (x.1.1, dimOf x.1.1)) encX
      (encList Encoding.encRat) := rowLP.comp (hS.prod (dimOfP.comp hS))
  have hc := ComputableInPolyTime.listGetDWithInput hcv hI 0
  have hz := ComputableInPolyTime.listGetDWithInput hZ hI 0
  have hf : ComputableInPolyTime
      (fun x : (List Bool × List ℚ) × ℕ => clamp01 (x.1.2.getD x.2 0 - gL x.1.1 x.1.2 x.2)) encX
      Encoding.encRat := by
    unfold clamp01 gL
    exact ComputableInPolyTime.rat_max' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.rat_min' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.rat_sub' hz (ComputableInPolyTime.rat_add' hsum hc)))
  have hl : ComputableInPolyTime (fun p : List Bool × List ℚ => List.range (dimOf p.1))
      (encPair encBits (encList Encoding.encRat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp (dimOfP.comp (ComputableInPolyTime.fst encBits _))
  have h := ComputableInPolyTime.mapWithInput
    (f := fun (p : List Bool × List ℚ) (i : ℕ) => clamp01 (p.2.getD i 0 - gL p.1 p.2 i)) hl hf
  exact h

theorem encRat_eq' (q : ℚ) : CoupledMinMaxHardness.encRat q =
    [(encIntBin q.num).headD false] ++ (frame (encIntBin q.num).tail ++ frame q.den.bits) := by
  have := encRat_eq q []
  simp only [List.append_nil] at this
  rw [this]; simp

theorem cmmhRatP {α : Type} {input : α ↪ List Bool} :
    ComputableInPolyTime (fun p : α × ℚ => CoupledMinMaxHardness.encRat p.2)
      (encPair input Encoding.encRat) encBits := by
  have hq := ComputableInPolyTime.snd input Encoding.encRat
  have he : ComputableInPolyTime (fun p : α × ℚ => encIntBin p.2.num) (encPair input Encoding.encRat)
      encBits :=
    (ComputableInPolyTime.of_eq (f := fun z : ℤ => encIntBin z) (encIn := encIntBin)
      (encOut := encBits) (fun _ => rfl)).comp (ComputableInPolyTime.rat_num.comp hq)
  have hb : ComputableInPolyTime (fun p : α × ℚ => [(encIntBin p.2.num).headD false])
      (encPair input Encoding.encRat) encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b : Bool => [b])).comp ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits)
        false).comp he)
  have ht : ComputableInPolyTime (fun p : α × ℚ => frame (encIntBin p.2.num).tail)
      (encPair input Encoding.encRat) encBits :=
    ComputableInPolyTime.frame.comp (tailP.comp he)
  have hd : ComputableInPolyTime (fun p : α × ℚ => frame p.2.den.bits)
      (encPair input Encoding.encRat) encBits :=
    ComputableInPolyTime.frame.comp ((ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat)
      (encOut := encBits) (fun _ => rfl)).comp (ComputableInPolyTime.rat_den.comp hq))
  have h := ComputableInPolyTime.bitsAppend hb (ComputableInPolyTime.bitsAppend ht hd)
  simpa only [← encRat_eq'] using h

theorem ansP : ComputableInPolyTime (fun p : List Bool × List ℚ => ansF p.2)
    (encPair encBits (encList Encoding.encRat)) encBits := by
  have hz := ComputableInPolyTime.snd encBits (encList Encoding.encRat)
  have h1 : ComputableInPolyTime (fun p : List Bool × List ℚ => frame p.2.length.bits)
      (encPair encBits (encList Encoding.encRat)) encBits :=
    ComputableInPolyTime.frame.comp ((ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat)
      (encOut := encBits) (fun _ => rfl)).comp (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list Encoding.encRat).comp hz)))
  have h2 : ComputableInPolyTime
      (fun p : List Bool × List ℚ => p.2.flatMap CoupledMinMaxHardness.encRat)
      (encPair encBits (encList Encoding.encRat)) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput
      (f := fun (_ : List Bool × List ℚ) (q : ℚ) => CoupledMinMaxHardness.encRat q) hz cmmhRatP
  have h := ComputableInPolyTime.bitsAppend h1 h2
  exact h

theorem MFP (N : ℕ) : ComputableInPolyTime (MFn N) encBits encNat := by
  have hd : ComputableInPolyTime (fun s => (dimOf s : ℕ)) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp dimOfP
  unfold MFn polyA
  fun_prop

end P

end LMEMSol

theorem solution (ρ : ℝ) (hρ : 0 < ρ) :
    CoupledMinMaxHardness.InPPAD (CoupledMinMaxHardness.linVI ρ) := by
  obtain ⟨N0, hN0⟩ := exists_nat_ge (1 / ρ)
  have hN : 1 ≤ max N0 1 := le_max_right _ _
  have hρN : 1 ≤ ρ * ((max N0 1 : ℕ) : ℝ) := by
    have h1 : (N0 : ℝ) ≤ ((max N0 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left N0 1
    have h2 : 1 / ρ ≤ ((max N0 1 : ℕ) : ℝ) := hN0.trans h1
    rw [div_le_iff₀ hρ] at h2; linarith
  have hred : CardinalMatching.SearchReduces (CoupledMinMaxHardness.linVI ρ) QuasiStrictNE.EndOfLine :=
    CorrelatedAuctionComplexity.Main.box_fixpoint_eol (CoupledMinMaxHardness.linVI ρ)
      LMEMSol.dimOf (LMEMSol.MFn (max N0 1)) (fun s => 1 + (LMEMSol.dimOf s : ℚ)) LMEMSol.Tm
      (fun _ z => LMEMSol.ansF z) LMEMSol.P.dimOfP (LMEMSol.P.MFP _) LMEMSol.P.TmP LMEMSol.P.ansP
      (fun s hs => LMEMSol.spec ρ (max N0 1) hN hρN s hs)
  refine ⟨fun s hs => ?_, hred⟩
  obtain ⟨f, g, -, -, hfg⟩ := hred
  obtain ⟨hv, ha⟩ := hfg s hs
  obtain ⟨t, ht⟩ := ContiguousCake597.Approximate.eol_total _ hv
  exact ⟨_, ha t ht⟩
