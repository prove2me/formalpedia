-- Prove2me | solution 1 for syracuse_cycle_mechanical_distance
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T23:44:23.522189+00:00
-- url     : https://prove2.me/submissions/39e99aa3-3107-49a1-9691-4d8e6d4c80c5

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation

/-!
# Cyclic runs of a Syracuse affine word

The affine quotient at each rotation provides an integer state. Splitting the word after each
exit letter gives exact run equations and a reciprocal bound on the logarithmic gap, as in
Theorem 2.2 of *Syracuse cycles of arbitrary discrepancy width*.
-/

set_option autoImplicit false

namespace SyracuseCapacity
open scoped BigOperators

/-- Composing two affine words gives the indicated affine constant. -/
private lemma word_constant_append (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
      simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
      rw [ih, pow_add, pow_add]
      ring

/-- A positive difference between the two word powers is odd. -/
private lemma word_gap_odd (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : 0 < w.sum := by
    by_contra h; have hz : w.sum = 0 := by omega
    simp [hz] at hgap
  rw [Nat.odd_sub' hgap.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero (by omega))

/-- Moving the first letter to the end relates the two affine constants without subtraction. -/
private lemma word_rotation_balance (a : ℕ) (w : List ℕ) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) + 3 ^ (a :: w).length =
      3 * syracuseAffineConstant (a :: w) + 2 ^ (a :: w).sum := by
  simp only [List.rotate_cons_succ, List.rotate_zero, word_constant_append,
    List.sum_cons, List.length_cons, syracuseAffineConstant,
    List.length_nil, pow_zero, mul_zero, add_zero]
  rw [pow_add, pow_succ]
  ring

/-- With a positive gap, moving the first letter gives the exact affine row on constants. -/
private lemma word_rotation_row (a : ℕ) (w : List ℕ)
    (hgap : 3 ^ (a :: w).length < 2 ^ (a :: w).sum) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) =
      3 * syracuseAffineConstant (a :: w) + (2 ^ (a :: w).sum - 3 ^ (a :: w).length) := by
  have h := word_rotation_balance a w
  omega

/-- The odd gap still divides the affine constant after a one-letter rotation. -/
private lemma word_rotation_dvd_one (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate 1) := by
  cases w with
  | nil => contradiction
  | cons a w =>
      have hrow := word_rotation_row a w hgap
      have hd := dvd_add (dvd_mul_of_dvd_right hdiv 3) (dvd_refl (2 ^ (a :: w).sum - 3 ^ (a :: w).length))
      rw [← hrow] at hd
      exact ((word_gap_odd (a :: w) hgap).coprime_two_right.pow_right a).dvd_of_dvd_mul_left hd

/-- Divisibility of the affine constant persists at every cyclic cut. -/
private lemma word_rotation_dvd (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) (d : ℕ) :
    (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate d) := by
  induction d with
  | zero => simpa using hdiv
  | succ d ih =>
      have hlen : (w.rotate d).length = w.length := List.length_rotate _ _
      have hsum : (w.rotate d).sum = w.sum := (List.rotate_perm _ _).sum_eq
      have hw' : w.rotate d ≠ [] := by simpa using hw
      have hgap' : 3 ^ (w.rotate d).length < 2 ^ (w.rotate d).sum := by simpa only [hlen, hsum] using hgap
      have hdiv' : (2 ^ (w.rotate d).sum - 3 ^ (w.rotate d).length) ∣ syracuseAffineConstant (w.rotate d) := by simpa only [hlen, hsum] using ih
      simpa only [hlen, hsum, List.rotate_rotate] using word_rotation_dvd_one (w.rotate d) hw' hgap' hdiv'

/-- The candidate integer state is the quotient of the affine constant by the power gap. -/
private def wordState (w : List ℕ) : ℕ := syracuseAffineConstant w / (2 ^ w.sum - 3 ^ w.length)

/-- Divisibility recovers the affine constant from the candidate state. -/
private lemma word_state_factor (w : List ℕ)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (2 ^ w.sum - 3 ^ w.length) * wordState w = syracuseAffineConstant w := by
  exact Nat.mul_div_cancel' hdiv

/-- The candidate states of consecutive rotations satisfy the affine shortcut equation. -/
private lemma word_state_row (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    2 ^ w.head! * wordState (w.rotate 1) = 3 * wordState w + 1 := by
  have hrot := word_rotation_dvd_one w hw hgap hdiv
  have hc := word_state_factor w hdiv
  have hr := word_state_factor (w.rotate 1)
    (by simpa only [List.length_rotate, (List.rotate_perm w 1).sum_eq] using hrot)
  have hD : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hgap
  rw [List.length_rotate, (List.rotate_perm w 1).sum_eq] at hr
  cases w with
  | nil => contradiction
  | cons a w =>
      have hrow := word_rotation_row a w hgap
      simp only [List.head!_cons]
      apply Nat.eq_of_mul_eq_mul_left hD
      calc
        _ = 2 ^ a * ((2 ^ (a :: w).sum - 3 ^ (a :: w).length) * wordState ((a :: w).rotate 1)) := by ring
        _ = _ := by rw [hr, hrow, ← hc]; ring

/-- The head of a rotation is the letter at the corresponding cut. -/
private lemma word_head_rotate (w : List ℕ) (d : ℕ) (hd : d < w.length) :
    (w.rotate d).head! = w[d] := by
  rw [List.head!_eq_head?_getD, List.head?_rotate hd, List.getElem?_eq_getElem hd]
  rfl

/-- The candidate state at a cyclic cut, with the denominator of the original word. -/
def stateAt (w : List ℕ) (d : ℕ) : ℕ :=
  syracuseAffineConstant (w.rotate d) / (2 ^ w.sum - 3 ^ w.length)

/-- Length and letter sum invariance identify the two quotient descriptions. -/
private lemma stateAt_eq_wordState_rotate (w : List ℕ) (d : ℕ) :
    stateAt w d = wordState (w.rotate d) := by
  simp only [stateAt, wordState, List.length_rotate, (List.rotate_perm w d).sum_eq]

/-- The letter at an in-range cut gives the exact affine row to the next cut. -/
lemma stateAt_step (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (d : ℕ) (hd : d < w.length) :
    2 ^ (w.getD d 0) * stateAt w (d + 1) = 3 * stateAt w d + 1 := by
  have hne : w.rotate d ≠ [] := by simpa using hw
  have hg : 3 ^ (w.rotate d).length < 2 ^ (w.rotate d).sum := by
    simpa only [List.length_rotate, (List.rotate_perm w d).sum_eq] using hgap
  have hrot : (2 ^ (w.rotate d).sum - 3 ^ (w.rotate d).length) ∣
      syracuseAffineConstant (w.rotate d) := by
    simpa only [List.length_rotate, (List.rotate_perm w d).sum_eq]
      using word_rotation_dvd w hw hgap hdiv d
  have hr := word_state_row (w.rotate d) hne hg hrot
  rw [List.rotate_rotate, word_head_rotate w d hd] at hr
  have hget : w.getD d 0 = w[d] := by
    exact List.getD_eq_getElem w 0 hd
  rw [hget, stateAt_eq_wordState_rotate, stateAt_eq_wordState_rotate]
  exact hr

/-- A lower bound on the rotated affine constants gives a lower bound on the states at every cut. -/
lemma stateAt_lower_bound (w : List ℕ) (B : ℕ) (hw : w ≠ [])
    (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (hb : ∀ j < w.length,
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate j)) :
    ∀ j, B ≤ stateAt w j := by
  intro j
  have hp : 0 < w.length := List.length_pos_iff.mpr hw
  have hdiv := word_rotation_dvd w hw hg hd (j % w.length)
  have hf := Nat.mul_div_cancel' hdiv
  change (2 ^ w.sum - 3 ^ w.length) * stateAt w (j % w.length) =
    syracuseAffineConstant (w.rotate (j % w.length)) at hf
  have hineq := hb (j % w.length) (Nat.mod_lt j hp)
  rw [← hf, mul_comm B] at hineq
  have hD : 0 < (2 ^ w.sum - 3 ^ w.length) := Nat.sub_pos_of_lt hg
  have hq : B ≤ stateAt w (j % w.length) := by
    by_contra! hn
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hn hD)) hineq
  simpa only [stateAt,List.rotate_mod] using hq

/-- A run is described by the number of unit letters and its terminal exit letter. -/
private abbrev Chunk := ℕ × ℕ

/-- Expand a run into its unit letters followed by its terminal exit letter. -/
private def chunkWord (c : Chunk) : List ℕ := List.replicate c.1 1 ++ [c.2]

/-- The terminal exit adds one letter to the unit letters. -/
private lemma chunk_length (c : Chunk) : (chunkWord c).length = c.1 + 1 := by
  simp [chunkWord]

/-- An exit contributes one letter of size at least two. -/
private lemma chunk_filter (c : Chunk) (he : 2 ≤ c.2) :
    ((chunkWord c).filter (fun a => 2 ≤ a)).length = 1 := by
  rcases c with ⟨k,e⟩
  have hone (j : ℕ) : (List.replicate j (1 : ℕ)).filter (fun a => 2 ≤ a) = [] := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih]
  simp [chunkWord, hone, he]

/-- A positive word ending at an exit decomposes into successive runs. -/
private lemma chunks_of_terminal_exit (u : List ℕ) (e : ℕ) (he : 2 ≤ e)
    (hp : ∀ a ∈ u, 0 < a) :
    ∃ c : Chunk, ∃ cs : List Chunk,
      (c :: cs).flatMap chunkWord = u ++ [e] ∧
      ∀ j ∈ c :: cs, 2 ≤ j.2 := by
  induction u with
  | nil =>
    exact ⟨(0,e), [], by simp [chunkWord], by simpa using he⟩
  | cons a us ih =>
    obtain ⟨c,cs,hc,hcs⟩ := ih (fun b hb => hp b (by simp [hb]))
    by_cases ha : 2 ≤ a
    · refine ⟨(0,a), c :: cs, ?_, ?_⟩
      · change chunkWord (0,a) ++ (c :: cs).flatMap chunkWord = a :: (us ++ [e])
        rw [hc]
        simp [chunkWord]
      · intro j hj
        rcases List.mem_cons.mp hj with h | h
        · simpa [h] using ha
        · exact hcs j h
    · have h1 : a = 1 := by
        have := hp a (by simp)
        omega
      refine ⟨(c.1 + 1,c.2), cs, ?_, ?_⟩
      · change chunkWord (c.1+1,c.2) ++ cs.flatMap chunkWord = a :: (us ++ [e])
        rw [← hc, List.flatMap_cons, h1]
        simp [chunkWord, List.replicate_succ]
      · intro j hj
        rcases List.mem_cons.mp hj with h | h
        · simpa [h] using hcs c (by simp)
        · exact hcs j (by simp [h])

/-- The run lengths add to the word length, and the exits count the runs. -/
private lemma chunks_totals (cs : List Chunk) (he : ∀ c ∈ cs, 2 ≤ c.2) :
    (cs.flatMap chunkWord).length = (cs.map (fun c => c.1+1)).sum ∧
    ((cs.flatMap chunkWord).filter (fun a => 2 ≤ a)).length = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hl, hf⟩ := ih (fun j hj => he j (by simp [hj]))
    have hc := chunk_filter c (he c (by simp))
    simp [chunk_length, hl, hf, hc, Nat.add_comm]

/-- A word with positive letters and a positive power gap has an exit. -/
private lemma exit_exists (w : List ℕ) (hp : ∀ a ∈ w, 0 < a)
    (hg : 3 ^ w.length < 2 ^ w.sum) : ∃ e ∈ w, 2 ≤ e := by
  by_contra! hn
  have eq : w.sum = w.length := by
    clear hg
    induction w with
    | nil => rfl
    | cons a w ih =>
      have ha := hp a (by simp)
      have hb := hn a (by simp)
      have ht := ih (fun b hb => hp b (by simp [hb]))
        (fun b hb => hn b (by simp [hb]))
      simp only [List.sum_cons, List.length_cons]
      omega
  rw [eq] at hg
  have h : (2 : ℕ) ^ w.length ≤ 3 ^ w.length := Nat.pow_le_pow_left (by decide) _
  omega

/-- Rotate a cyclic word to end at an exit, then decompose it into runs. -/
private lemma circular_chunks (w : List ℕ) (hp : ∀ a ∈ w, 0 < a)
    (hg : 3 ^ w.length < 2 ^ w.sum) :
    ∃ d : ℕ, ∃ c : Chunk, ∃ cs : List Chunk,
      (c :: cs).flatMap chunkWord = w.rotate d ∧
      (∀ j ∈ c :: cs, 2 ≤ j.2) ∧
      ((c :: cs).map (fun j => j.1+1)).sum = w.length ∧
      (c :: cs).length = (w.filter (fun a => 2 ≤ a)).length := by
  obtain ⟨e, hem, he⟩ := exit_exists w hp hg
  obtain ⟨u,v,hw⟩ := List.append_of_mem hem
  have hrot : w.rotate (u ++ [e]).length = (v ++ u) ++ [e] := by
    rw [hw]
    simpa only [List.append_assoc, List.singleton_append] using
      (List.rotate_append_length_eq (u ++ [e]) v)
  have hp' : ∀ a ∈ v ++ u, 0 < a := by
    intro a ha
    apply hp a
    rw [hw]
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto
  obtain ⟨c,cs,hc,hec⟩ := chunks_of_terminal_exit (v ++ u) e he hp'
  have hf : (c :: cs).flatMap chunkWord = w.rotate (u ++ [e]).length := hc.trans hrot.symm
  obtain ⟨hl,hcount⟩ := chunks_totals (c :: cs) hec
  rw [hf] at hl hcount
  exact ⟨(u ++ [e]).length, c, cs, hf, hec,
    hl.symm.trans (List.length_rotate _ _),
    hcount.symm.trans ((List.rotate_perm _ _).filter _).length_eq⟩


/-- The logarithmic contribution of the affine increment at an odd step. -/
private noncomputable def logCharge (x : ℕ) : ℝ := Real.log (1 + 1/(3*(x : ℝ)))

/-- The logarithmic contribution is bounded by the affine increment divided by the linear term. -/
private lemma logCharge_le (x : ℕ) (hx : 0 < x) : logCharge x ≤ 1/(3*(x : ℝ)) := by
  unfold logCharge
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/(3*(x : ℝ)) by positivity)
  linarith

/-- An affine path with a constraint on the starting state of each row and an accumulated logarithmic contribution. -/
private def AffineRows (B : ℕ → Prop) : ℕ → List ℕ → ℕ → ℝ → Prop
  | x, [], z, L => x = z ∧ L = 0
  | x, a :: as, z, L => B x ∧ ∃ y : ℕ, ∃ T : ℝ,
      2^a*y = 3*x+1 ∧ AffineRows B y as z T ∧ L = logCharge x + T

/-- Indexed affine equations and lower bounds give a path with a total logarithmic contribution. -/
private lemma affineRows_of_indexed (B : ℕ → Prop) (xs : ℕ → ℕ) (w : List ℕ) (t : ℕ)
    (hbase : ∀ j < w.length, B (xs (t+j)))
    (hrow : ∀ j (hj : j < w.length), 2 ^ w[j] * xs (t+j+1) = 3 * xs (t+j) + 1) :
    ∃ L : ℝ, AffineRows B (xs t) w (xs (t+w.length)) L := by
  induction w generalizing t with
  | nil => exact ⟨0,by simp [AffineRows]⟩
  | cons a w ih =>
    have hb : B (xs t) := by simpa using hbase 0 (by simp)
    have h0 := hrow 0 (by simp)
    change 2^a * xs (t+1) = 3*xs t+1 at h0

    have hbase' : ∀ j < w.length, B (xs ((t+1)+j)) := by
      intro j hj
      have hh := hbase (j+1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    have hrow' : ∀ j (hj : j < w.length),
        2 ^ w[j] * xs ((t+1)+j+1) = 3*xs ((t+1)+j)+1 := by
      intro j hj
      have hh := hrow (j+1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    obtain ⟨T,hT⟩ := ih (t+1) hbase' hrow'
    refine ⟨logCharge (xs t)+T,hb,xs (t+1),T,h0,?_,rfl⟩
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hT

/-- Splitting a path at a word boundary adds the two logarithmic contributions. -/
private lemma affineRows_append (B : ℕ → Prop) (x z : ℕ) (u v : List ℕ) (L : ℝ) :
    AffineRows B x (u ++ v) z L ↔ ∃ y A C,
      AffineRows B x u y A ∧ AffineRows B y v z C ∧ L = A+C := by
  induction u generalizing x L with
  | nil =>
    constructor
    · intro h
      exact ⟨x,0,L,⟨rfl,rfl⟩,h,by simp⟩
    · rintro ⟨y,A,C,⟨hxy,hA⟩,h,hL⟩
      subst y
      subst A
      simpa [show L = C by simpa using hL] using h
  | cons a u ih =>
    constructor
    · rintro ⟨hb,s,T,hs,ht,hL⟩
      obtain ⟨y,A,C,hA,hC,hT⟩ := (ih s T).mp ht
      refine ⟨y,logCharge x+A,C,⟨hb,s,A,hs,hA,rfl⟩,hC,?_⟩
      rw [hL,hT,add_assoc]
    · rintro ⟨y,D,C,⟨hb,s,A,hs,hA,hD⟩,hC,hL⟩
      refine ⟨hb,s,A+C,hs,(ih s (A+C)).mpr ⟨y,A,C,hA,hC,rfl⟩,?_⟩
      rw [hL,hD,add_assoc]

/-- A run contributes strictly less than the reciprocal of its starting state. -/
private lemma charged_chunk_mass {B : ℕ → Prop} (k e n z : ℕ) (L : ℝ) (hn : 0 < n)
    (h : AffineRows B n (chunkWord (k,e)) z L) :
    L < 1/(n : ℝ) := by
  induction k generalizing n L with
  | zero =>
    obtain ⟨_,_,_,_,⟨_,hT⟩,hL⟩ := h
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hL,hT,add_zero]
    refine (logCharge_le n hn).trans_lt ?_
    exact one_div_lt_one_div_of_lt hp (by linarith)
  | succ k ih =>
    have hh : AffineRows B n (1 :: chunkWord (k,e)) z L := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨_,y,T,hy,ht,hL⟩ := hh
    norm_num at hy
    have hypos : 0 < y := by omega
    have hy' : 2*(y : ℝ) = 3*(n : ℝ)+1 := by exact_mod_cast hy
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hp' : (0 : ℝ) < y := by exact_mod_cast hypos
    have hinv : (1 : ℝ)/(y : ℝ) ≤ 2/(3*(n : ℝ)) := by
      apply (div_le_div_iff₀ hp' (by positivity)).2
      nlinarith
    calc
      L = logCharge n + T := hL
      _ < 1/(3*(n : ℝ)) + 1/(y : ℝ) := add_lt_add_of_le_of_lt (logCharge_le n hn) (ih (n := y) (L := T) hypos ht)
      _ ≤ 1/(3*(n : ℝ)) + 2/(3*(n : ℝ)) := add_le_add le_rfl hinv
      _ = 1/(n : ℝ) := by field_simp; ring

/-- The logarithmic contributions telescope to the word gap and the endpoint logarithms. -/
private lemma charged_rows_telescope {B : ℕ → Prop} (x z : ℕ) (w : List ℕ) (L : ℝ)
    (hx : 0 < x) (h : AffineRows B x w z L) :
    L = (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 +
      Real.log z - Real.log x := by
  induction w generalizing x L with
  | nil =>
    obtain ⟨hxy,hL⟩ := h
    subst z
    simp [hL]
  | cons a w ih =>
    obtain ⟨_,y,T,hy,ht,hL⟩ := h
    have hyp : 0 < y := by
      by_contra! hzero
      have hz : y = 0 := by omega
      simp [hz] at hy
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hy' : (0 : ℝ) < y := by exact_mod_cast hyp
    have hh : (2 : ℝ)^a * (y:ℝ) = 3*(x:ℝ)+1 := by exact_mod_cast hy
    have he : 1 + (1 : ℝ)/(3*(x:ℝ)) = (2^a*(y:ℝ))/(3*(x:ℝ)) := by
      rw [hh]
      field_simp
    have hid : logCharge x = (a : ℝ)*Real.log 2 - Real.log 3 + Real.log y - Real.log x := by
      unfold logCharge
      rw [he, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hy'.ne', Real.log_pow,
        Real.log_mul (by norm_num) hx'.ne']
      ring
    rw [hL,hid,ih y T hyp ht, List.sum_cons, List.length_cons]
    push_cast
    ring

/-- Iterating the affine equations of a run gives the shifted shortcut identity. -/
private lemma chunk_row {B : ℕ → Prop} (k e n z : ℕ) (L : ℝ) (he : 2 ≤ e)
    (h : AffineRows B n (chunkWord (k,e)) z L) :
    2 ^ (k+1) * (2 ^ (e-1) * z + 1) = 3 ^ (k+1) * (n+1) := by
  induction k generalizing n L with
  | zero =>
    obtain ⟨_,y,_,hy,⟨hyz,_⟩,_⟩ := h
    subst y
    have hf : 2 * 2 ^ (e-1) = (2 : ℕ)^e := by
      rw [mul_comm, ← pow_succ, show e-1+1=e by omega]
    calc
      _ = (2 * 2 ^ (e-1)) * z + 2 := by ring
      _ = _ := by rw [hf,hy]; ring
  | succ k ih =>
    have hr : AffineRows B n (1 :: chunkWord (k,e)) z L := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨_,y,T,hy,hyz,_⟩ := hr
    have hy' : 2 * (y+1) = 3 * (n+1) := by
      norm_num at hy
      omega
    calc
      _ = 2 * (2 ^ (k+1) * (2 ^ (e-1) * z + 1)) := by rw [pow_succ _ (k+1)]; ring
      _ = 2 * (3 ^ (k+1) * (y+1)) := by rw [ih y T hyz]
      _ = 3 ^ (k+1) * (2 * (y+1)) := by ring
      _ = _ := by rw [hy', pow_succ _ (k+1)]; ring

/-- Coprimality of the two powers splits the shifted shortcut identity at its positive cofactor. -/
private lemma chunk_cofactor {B : ℕ → Prop} (k e n z : ℕ) (L : ℝ) (he : 2 ≤ e)
    (h : AffineRows B n (chunkWord (k, e)) z L) :
    ∃ q : ℕ, 0 < q ∧ n + 1 = 2 ^ (k + 1) * q ∧
      2 ^ (e - 1) * z + 1 = 3 ^ (k + 1) * q := by
  have hrow := chunk_row k e n z L he h
  have hcop : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) :=
    (((by decide : Odd (3 : ℕ)).coprime_two_right).pow_right (k + 1)).symm.pow_right (k + 1)
  have hd : (2 : ℕ) ^ (k + 1) ∣ 3 ^ (k + 1) * (n + 1) := ⟨_, hrow.symm⟩
  obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hd
  have hpos : 0 < q := Nat.pos_of_ne_zero (fun hzero => by simp [hzero] at hq)
  refine ⟨q, hpos, hq, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ (k + 1) by positivity)
  calc
    _ = 3 ^ (k + 1) * (n + 1) := hrow
    _ = _ := by rw [hq]; ring

/-- Endpoints, lengths, cofactor, and logarithmic contribution of one run. -/
private structure Run where
  n : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  charge : ℝ
deriving Inhabited

/-- A run meets the floor, satisfies the exact shortcut equations, and obeys the reciprocal bound. -/
private def Run.Valid (r : Run) (F : ℕ) : Prop :=
  F ≤ r.n ∧ 0 < r.a ∧ 0 < r.b ∧ 0 < r.q ∧
    r.n + 1 = 2 ^ r.a * r.q ∧ 2 ^ r.b * r.z + 1 = 3 ^ r.a * r.q ∧
    r.charge < 1 / (r.n : ℝ)

/-- The runs connect their endpoints in the given order from the initial to the terminal state. -/
private def RunChain (z : ℕ) : ℕ → List Run → Prop
  | x, [] => x = z
  | x, r :: rs => x = r.n ∧ RunChain z r.z rs

/-- A path on a concatenation of chunks gives one run per chunk and preserves length and charge totals. -/
private lemma runs_of_affineRows {F : ℕ} (hF : 0 < F) (cs : List Chunk) (x z : ℕ) (L : ℝ)
    (he : ∀ c ∈ cs, 2 ≤ c.2)
    (h : AffineRows (fun n => F ≤ n) x (cs.flatMap chunkWord) z L) :
    ∃ rs : List Run, rs.length = cs.length ∧ RunChain z x rs ∧
      (∀ r ∈ rs, r.Valid F) ∧ (rs.map Run.a).sum = (cs.map (fun c => c.1 + 1)).sum ∧
      (rs.map Run.charge).sum = L := by
  induction cs generalizing x L with
  | nil =>
    obtain ⟨h0, hL⟩ := h
    exact ⟨[], rfl, h0, by simp, rfl, by simpa using hL.symm⟩
  | cons c cs ih =>
    obtain ⟨y, A, C, ha, hc, hL⟩ :=
      (affineRows_append _ x z (chunkWord c) (cs.flatMap chunkWord) L).mp h
    have hcE := he c (by simp)
    have hb : F ≤ x := by
      rcases c with ⟨j, e⟩
      cases j <;>
        simp only [chunkWord, List.replicate_zero, List.replicate_succ,
          List.nil_append, List.cons_append] at ha <;>
        exact ha.1
    obtain ⟨q, hq, hN, hEq⟩ := chunk_cofactor c.1 c.2 x y A hcE ha
    obtain ⟨rs, hlen, hlink, hvalid, hk, hcharge⟩ := ih y C (fun d hd => he d (by simp [hd])) hc
    let r : Run := ⟨x, y, c.1 + 1, c.2 - 1, q, A⟩
    have hvalid_r : r.Valid F :=
      ⟨hb, Nat.succ_pos _, by dsimp [r]; omega, hq, hN, hEq,
        charged_chunk_mass c.1 c.2 x y A (hF.trans_le hb) ha⟩
    refine ⟨r :: rs, by simp [hlen], ⟨rfl, hlink⟩, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with hu | hu
      · simpa only [hu] using hvalid_r
      · exact hvalid u hu
    · simp [r, hk]
    · simp [r, hcharge, hL]

/-- A divisible positive-gap word gives a nonempty closed list of runs with the word's length and logarithmic gap. -/
private lemma cyclic_runs_of_divisibility (w : List ℕ) {F : ℕ} (hF : 0 < F)
    (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ j < w.length, F * (2 ^ w.sum - 3 ^ w.length) ≤
      syracuseAffineConstant (w.rotate j))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ (rs : List Run) (x : ℕ), 0 < rs.length ∧
      rs.length = (w.filter (fun a => 2 ≤ a)).length ∧ RunChain x x rs ∧
      (∀ r ∈ rs, r.Valid F) ∧ (rs.map Run.a).sum = w.length ∧
      (rs.map Run.charge).sum =
        (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hw : w ≠ [] := by
    rintro rfl
    simp at hgap
  obtain ⟨d, c, cs, hchunks, he, hlen, hcount⟩ := circular_chunks w hpositive hgap
  let v := w.rotate d
  have hv : v ≠ [] := by simpa [v] using hw
  have hvlen : v.length = w.length := List.length_rotate _ _
  have hvsum : v.sum = w.sum := (List.rotate_perm _ _).sum_eq
  have hvg : 3 ^ v.length < 2 ^ v.sum := by simpa only [hvlen, hvsum] using hgap
  have hvd : (2 ^ v.sum - 3 ^ v.length) ∣ syracuseAffineConstant v := by
    simpa only [hvlen, hvsum] using word_rotation_dvd w hw hgap hdiv d
  have hvbase (j : ℕ) : F ≤ stateAt v j := by
    simpa only [v, stateAt, List.rotate_rotate, List.length_rotate, (List.rotate_perm w d).sum_eq]
      using stateAt_lower_bound w F hw hgap hdiv hrotated (d + j)
  obtain ⟨L, hL⟩ := affineRows_of_indexed (fun n => F ≤ n) (stateAt v) v 0
    (fun j _ => by simpa only [Nat.zero_add] using hvbase j)
    (fun j hj => by
      have hh := stateAt_step v hv hvg hvd j hj
      simpa only [List.getD_eq_getElem v 0 hj, Nat.zero_add] using hh)
  have hcycle : AffineRows (fun n => F ≤ n) (stateAt v 0) v (stateAt v 0) L := by
    simpa [stateAt, List.rotate_length] using hL
  have hx : 0 < stateAt v 0 := hF.trans_le (hvbase 0)
  have ht := charged_rows_telescope (stateAt v 0) (stateAt v 0) v L hx hcycle
  have hgapL : L = (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
    rw [ht, hvlen, hvsum]
    ring
  have hc : AffineRows (fun n => F ≤ n) (stateAt v 0)
      ((c :: cs).flatMap chunkWord) (stateAt v 0) L := by
    rw [hchunks]
    exact hcycle
  obtain ⟨rs, hrlen, hlink, hvalid, hk, hcharge⟩ := runs_of_affineRows hF (c :: cs) _ _ L he hc
  have hrpos : 0 < rs.length := by
    rw [hrlen]
    exact Nat.succ_pos _
  exact ⟨rs, stateAt v 0, hrpos, hrlen.trans hcount, hlink, hvalid, hk.trans hlen,
    hcharge.trans hgapL⟩

/-- Express a sum over a list as a sum over its valid indices. -/
private lemma sum_map_eq_sum_range {A : Type} [AddCommMonoid A] {X : Type} [Inhabited X] (ns : List X) (f : X → A) :
    (ns.map f).sum = ∑ i ∈ Finset.range ns.length, f (ns.getD i default) := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.map_cons,List.sum_cons,List.getD_cons_zero,List.getD_cons_succ,ih,add_comm]

/-- Indexing a list in range returns one of its entries. -/
private lemma getD_mem_of_lt {X : Type} [Inhabited X] (ns : List X) (i : ℕ) (hi : i < ns.length) :
    ns.getD i default ∈ ns := by
  rw [List.getD_eq_getElem ns default hi]
  exact List.getElem_mem hi

/-- Consecutive runs meet at their shared state, with the final run ending at the designated endpoint. -/
private lemma run_link_at (rs : List Run) (x z : ℕ) (h : RunChain z x rs) :
    ∀ i < rs.length, (rs.getD i default).z =
      if i+1 < rs.length then (rs.getD (i+1) default).n else z := by
  induction rs generalizing x with
  | nil => simp
  | cons r rs ih =>
    intro i hi
    cases i with
    | zero =>
      cases rs with
      | nil => exact h.2
      | cons s ss => exact h.2.1
    | succ i =>
      have hi' : i<rs.length := by simpa using hi
      have hh := ih r.z h.2 i hi'
      have htest : (i+1+1 < (r::rs).length) ↔ i+1<rs.length := by simp
      simpa only [List.getD_cons_succ,htest] using hh

/-- In a nonempty closed list of runs, the final run returns to the first starting state. -/
private lemma run_link_mod (rs : List Run) (x : ℕ) (h : RunChain x x rs) (hn : 0<rs.length) :
    ∀ i < rs.length, (rs.getD i default).z=(rs.getD ((i+1)%rs.length) default).n := by
  intro i hi
  have hh := run_link_at rs x x h i hi
  by_cases hi' : i+1<rs.length
  · rwa [Nat.mod_eq_of_lt hi',if_pos hi'] at *
  · have hl : i+1=rs.length := by omega
    have hfirst : (rs.getD 0 default).n=x := by
      cases rs with
      | nil => simp at hn
      | cons r rs => exact h.1.symm
    rw [hl,Nat.mod_self,hfirst]
    simpa only [if_neg hi'] using hh

/-- Every full-period sum is unchanged when its starting index shifts. -/
private lemma sum_range_periodic {A : Type} [AddCommMonoid A] (f : ℕ → A) (p : ℕ) (hp : 0<p)
    (h : ∀ i, f (i+p)=f i) (t : ℕ) :
    (∑ j ∈ Finset.range p, f (t+j)) = ∑ j ∈ Finset.range p, f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih,Finset.sum_range_succ,Finset.sum_range_succ' (f := fun j => f (t+j))]
    rw [show t+1+k=t+(k+1) by omega,h]
    simp only [Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show t+1+j=t+(j+1) by omega]

/-- Read the run at an arbitrary index by reducing it modulo the period. -/
private def runAt (rs : List Run) (i : ℕ) : Run :=
  rs.getD (i%rs.length) default

/-- Reading a run is periodic in the number of runs. -/
private lemma runAt_period (rs : List Run) (i : ℕ) : runAt rs (i+rs.length)=runAt rs i := by
  simp [runAt]

/-- Every entry in the periodic extension is valid. -/
private lemma runAt_valid {F : ℕ} (rs : List Run) (hn : 0<rs.length)
    (hgood : ∀ r ∈ rs, Run.Valid r F) (i : ℕ) : Run.Valid (runAt rs i) F :=
  hgood _ (getD_mem_of_lt rs _ (Nat.mod_lt i hn))

/-- The periodic extension preserves adjacency of endpoints. -/
private lemma runAt_link (rs : List Run) (x : ℕ) (hn : 0<rs.length)
    (h : RunChain x x rs) (i : ℕ) : (runAt rs i).z = (runAt rs (i+1)).n := by
  have hh := run_link_mod rs x h hn (i%rs.length) (Nat.mod_lt i hn)
  simpa only [runAt,Nat.mod_add_mod] using hh

/-- A strict pointwise comparison over a nonempty list gives a strict comparison of sums. -/
private lemma sum_map_lt_sum_map {X : Type*} (l : List X) (f g : X→ℝ)
    (hn : l ≠ []) (h : ∀ x ∈ l, f x < g x) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => exact False.elim (hn rfl)
  | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      have hhead := h x (by simp)
      have htail : (xs.map f).sum ≤ (xs.map g).sum := by
        by_cases hnil : xs=[]
        · simp [hnil]
        · exact (ih hnil (fun y hy => h y (List.mem_cons_of_mem x hy))).le
      exact add_lt_add_of_lt_of_le hhead htail

/-- Divisibility yields cyclic run equations, the full word length in every run window, and the
strict reciprocal bound on the logarithmic gap (shortcut identities and charge, Theorem 2.2). -/
theorem runs_of_divisibility (w : List ℕ) {F : ℕ} (hF : 0 < F)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i, i < w.length →
      F * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ (n a b q : ℕ → ℕ),
      let h := (w.filter (fun a => 2 ≤ a)).length
      (∀ i, F ≤ n i ∧ 0 < a i ∧ 0 < b i ∧ 0 < q i ∧
        n i + 1 = 2 ^ a i * q i ∧ 2 ^ b i * n (i + 1) + 1 = 3 ^ a i * q i) ∧
      (∀ i, (∑ j ∈ Finset.range h, a (i + j)) = w.length) ∧
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 <
        ∑ i ∈ Finset.range h, 1 / (n i : ℝ) := by
  obtain ⟨rs, x, hpos, hcount, hlink, hvalid, hlength, hcharge⟩ :=
    cyclic_runs_of_divisibility w hF hpositive hgap hrotated hdiv
  have sum_runAt {A : Type} [AddCommMonoid A] (f : Run → A) :
      (∑ i ∈ Finset.range rs.length, f (runAt rs i)) = (rs.map f).sum := by
    rw [sum_map_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [runAt, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  refine ⟨fun i => (runAt rs i).n, fun i => (runAt rs i).a, fun i => (runAt rs i).b,
    fun i => (runAt rs i).q, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hb, ha, hbpos, hq, hfirst, hsecond, _⟩ := runAt_valid rs hpos hvalid i
    rw [runAt_link rs x hpos hlink i] at hsecond
    exact ⟨hb, ha, hbpos, hq, hfirst, hsecond⟩
  · intro i
    rw [← hcount]
    calc
      _ = ∑ j ∈ Finset.range rs.length, (runAt rs j).a :=
        sum_range_periodic (fun j => (runAt rs j).a) rs.length hpos
          (fun j => congrArg Run.a (runAt_period rs j)) i
      _ = _ := (sum_runAt Run.a).trans hlength
  · rw [← hcount, ← hcharge]
    have hne : rs ≠ [] := List.length_pos_iff.mp hpos
    calc
      _ < (rs.map (fun r => 1 / (r.n : ℝ))).sum :=
        sum_map_lt_sum_map rs Run.charge (fun r => 1 / (r.n : ℝ)) hne
          (fun r hr => (hvalid r hr).2.2.2.2.2.2)
      _ = _ := (sum_runAt (fun r => 1 / (r.n : ℝ))).symm

end SyracuseCapacity

/-!
# Data for the reciprocal mass of a finite shortcut permutation

Each dyadic scale has twenty-four lifts per parity class. The coefficient
`weight` counts an upper bound on the lifts that can reach the lower cutoff.
-/

set_option autoImplicit false

namespace SyracuseDrift

/-- One ordinary Collatz step followed, when necessary, by a division by two. -/
def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x + 1) / 2

/-- A finite population above the specified floor permuted by the shortcut. -/
structure Population (S : Finset ℕ) : Prop where
  floor : ∀ x ∈ S, 6148849664 ≤ x
  unit : ∀ x ∈ S, x % 3 ≠ 0
  closed : ∀ x ∈ S, step x ∈ S
  inj : Set.InjOn step (S : Set ℕ)

/-- Count the odd starting states in the first n shortcut steps. -/
def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => oddCount x n + (step^[n] x) % 2

/-- Lower endpoint of a dyadic interval, truncated at the given floor. -/
def lower (n : ℕ) : ℕ := max 6148849664 (12 * 2^n)

/-- First lift which the upper affine estimate does not exclude. -/
def cutoff (n a : ℕ) : ℕ := ((lower n + 1) * 2^a - 3^a) / (3^a * 2^a)

/-- At least one lift in every three is a multiple of three. -/
def weight (n a : ℕ) : ℕ :=
  let m := 24 - cutoff n a
  m - m / 3

/-- A weighted binomial row bounding the population of one shell. -/
def shellBound (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n+1), n.choose a * weight n a

/-- A quarter of the reciprocal mass estimate rounded upward to millionths. -/
def rounded (n : ℕ) : ℕ := (250000 * shellBound n + lower n - 1) / lower n

end SyracuseDrift

/-!
# The shortcut population of an affine word

The exact rows give an odd orbit. Expanding each row into its ordinary shortcut
steps produces a finite permutation. Logarithmic telescoping and reciprocal
permutation then bound the affine word's logarithmic gap by its population mass.
-/

set_option autoImplicit false

namespace SyracuseDrift
open SyracuseCapacity (stateAt stateAt_step stateAt_lower_bound)
open scoped BigOperators

/-- The exponent at a cyclic word position. -/
private def letterAt (w : List ℕ) (i : ℕ) : ℕ :=
  w.getD (i % w.length) 0

/-- An affine word whose rotated quotients satisfy the exact positive-exponent rows. -/
private structure WordOrbit (w : List ℕ) : Prop where
  nonempty : w ≠ []
  letter_pos : ∀ i, 0 < letterAt w i
  row : ∀ i, 2 ^ letterAt w i * stateAt w (i + 1) = 3 * stateAt w i + 1

/-- Rotating through a full additional lap leaves the same rotation. -/
private theorem rotate_add_length (w : List ℕ) (i : ℕ) :
    w.rotate (i + w.length) = w.rotate i := by
  rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]

/-- Reducing a cut modulo the period preserves its quotient. -/
private theorem state_mod (w : List ℕ) (i : ℕ) :
    stateAt w (i % w.length) = stateAt w i := by
  simp only [stateAt, List.rotate_mod]

/-- Advancing after reducing a cut still gives the same next quotient. -/
private theorem state_succ_mod (w : List ℕ) (i : ℕ) :
    stateAt w (i % w.length + 1) = stateAt w (i + 1) := by
  rw [← state_mod w (i % w.length + 1), Nat.mod_add_mod, state_mod]

/-- Divisibility and positivity realize the affine word at every cyclic cut. -/
private theorem word_orbit (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) : WordOrbit w := by
  have hw : w ≠ [] := by
    rintro rfl
    simp at hgap
  have hp := List.length_pos_iff.mpr hw
  refine ⟨hw, ?_, ?_⟩
  · intro i
    rw [letterAt, List.getD_eq_getElem w 0 (Nat.mod_lt i hp)]
    exact hpositive _ (List.getElem_mem (Nat.mod_lt i hp))
  · intro i
    have hr := stateAt_step w hw hgap hdiv (i % w.length) (Nat.mod_lt i hp)
    rw [state_succ_mod, state_mod] at hr
    exact hr

/-- A positive exponent in the outgoing row makes the state odd. -/
private theorem WordOrbit.odd {w : List ℕ} (o : WordOrbit w) (i : ℕ) :
    ¬ 2 ∣ stateAt w i := by
  have hpow : 2 ∣ (2 : ℕ) ^ letterAt w i := by
    simpa only [pow_one] using pow_dvd_pow 2 (Nat.succ_le_of_lt (o.letter_pos i))
  have hrow : 2 ∣ 3 * stateAt w i + 1 := by
    rw [← o.row i]
    exact dvd_mul_of_dvd_left hpow _
  intro hn
  have h₁ := Nat.mod_eq_zero_of_dvd hrow
  have h₂ := Nat.mod_eq_zero_of_dvd hn
  omega

/-- The odd cofactor and exponent of a power-of-two factorization are unique. -/
private theorem odd_factor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- Equal entry states have equal outgoing exponents and equal succeeding states. -/
private theorem WordOrbit.successor_unique {w : List ℕ} (o : WordOrbit w) {i j : ℕ}
    (he : stateAt w i = stateAt w j) :
    letterAt w i = letterAt w j ∧ stateAt w (i + 1) = stateAt w (j + 1) := by
  apply odd_factor_unique (o.odd (i + 1)) (o.odd (j + 1))
  rw [o.row i, o.row j, he]

/-- Equal states force equality of the words rooted at their cuts. -/
private theorem WordOrbit.rotate_eq {w : List ℕ} (o : WordOrbit w) {i j : ℕ}
    (he : stateAt w i = stateAt w j) : w.rotate i = w.rotate j := by
  have hstate (k : ℕ) : stateAt w (i + k) = stateAt w (j + k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih =>
      simpa only [Nat.add_assoc] using (o.successor_unique ih).2
  apply List.ext_getElem (by simp only [List.length_rotate])
  intro k _ _
  have hp := List.length_pos_iff.mpr o.nonempty
  have hletter := (o.successor_unique (hstate k)).1
  simp only [letterAt, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at hletter
  simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k j] using hletter

/-- Primitivity gives distinct odd states on the cuts in one lap. -/
private theorem WordOrbit.injOn {w : List ℕ} (o : WordOrbit w)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w) :
    Set.InjOn (stateAt w) (Finset.range w.length : Set ℕ) := by
  have hlt (i j : ℕ) (hij : i < j) (hj : j < w.length) (hr : w.rotate i = w.rotate j) : False := by
    have he := congrArg (fun v : List ℕ => v.rotate (w.length - i)) hr
    simp only [List.rotate_rotate] at he
    rw [show i + (w.length - i) = w.length by omega,
      show j + (w.length - i) = (j - i) + w.length by omega,
      List.rotate_length, rotate_add_length] at he
    exact hprimitive (j - i) (by omega) (by omega) he.symm
  intro i hi j hj he
  have hi' : i < w.length := Finset.mem_range.mp hi
  have hj' : j < w.length := Finset.mem_range.mp hj
  have hr := o.rotate_eq he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hlt i j hij hj' hr).elim
  · exact hij
  · exact (hlt j i hji hi' hr.symm).elim

/-- Removing one power of two is the shortcut step on an even chain. -/
private theorem step_even_chain (x j : ℕ) : step (2 ^ (j + 1) * x) = 2 ^ j * x := by
  rw [pow_succ', mul_assoc, step]
  have hm : 2 * (2 ^ j * x) % 2 = 0 := by omega
  rw [if_pos hm]
  omega

/-- The first shortcut step lands at the top of the next halving chain. -/
private theorem WordOrbit.first_step {w : List ℕ} (o : WordOrbit w) (i : ℕ) :
    step (stateAt w i) = 2 ^ (letterAt w i - 1) * stateAt w (i + 1) := by
  have hodd : stateAt w i % 2 ≠ 0 := fun h => o.odd i (Nat.dvd_of_mod_eq_zero h)
  have hpow : (2 : ℕ) ^ letterAt w i = 2 * 2 ^ (letterAt w i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (o.letter_pos i))]
  rw [step, if_neg hodd, ← o.row i, hpow, mul_assoc]
  omega

/-- Every state on an incoming halving chain is prime to three. -/
private theorem WordOrbit.unit {w : List ℕ} (o : WordOrbit w) (i j : ℕ) :
    (2 ^ j * stateAt w (i + 1)) % 3 ≠ 0 := by
  intro hm
  rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hm) with hp | hs
  · exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hp)
  · have hrow : 3 ∣ 2 ^ letterAt w i * stateAt w (i + 1) := dvd_mul_of_dvd_right hs _
    rw [o.row i] at hrow
    have hz := Nat.mod_eq_zero_of_dvd hrow
    omega

/-- A primitive divisible word above the floor gives a finite shortcut
permutation containing the distinct odd states of its word positions. -/
theorem word_population (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ S : Finset ℕ, Population S ∧
      Set.InjOn (stateAt w) (Finset.range w.length : Set ℕ) ∧
      ∀ i < w.length, stateAt w i ∈ S ∧ stateAt w i % 2 ≠ 0 := by
  let o := word_orbit w hpositive hgap hdiv
  have hp := List.length_pos_iff.mpr o.nonempty
  have hfloor := stateAt_lower_bound w 6148849664 o.nonempty hgap hdiv hrotated
  let S := (Finset.range w.length).biUnion (fun i =>
    (Finset.range (letterAt w i)).image (fun j => 2 ^ j * stateAt w (i + 1)))
  have hS (x : ℕ) : x ∈ S ↔
      ∃ i < w.length, ∃ j < letterAt w i, 2 ^ j * stateAt w (i + 1) = x := by
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  have hmember (i j : ℕ) (hj : j < letterAt w i) : 2 ^ j * stateAt w (i + 1) ∈ S := by
    have he : letterAt w (i % w.length) = letterAt w i := by
      simp only [letterAt, Nat.mod_mod]
    exact (hS _).mpr ⟨i % w.length, Nat.mod_lt _ hp, j, by rwa [he], by rw [state_succ_mod]⟩
  have hodd_member (i : ℕ) : stateAt w i ∈ S := by
    have hm := hmember (i + w.length - 1) 0 (o.letter_pos _)
    have hi : i + w.length - 1 + 1 = i + w.length := by omega
    simpa only [pow_zero, one_mul, hi, stateAt, rotate_add_length] using hm
  have hclosed : Set.MapsTo step (S : Set ℕ) (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, _, j, hj, rfl⟩ := (hS x).mp hx
    cases j with
    | zero =>
      rw [pow_zero, one_mul, o.first_step]
      exact hmember (i + 1) (letterAt w (i + 1) - 1)
        (by have := o.letter_pos (i + 1); omega)
    | succ j =>
      rw [step_even_chain]
      exact hmember i j (by omega)
  have hsurj : Set.SurjOn step (S : Set ℕ) (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, _, j, hj, rfl⟩ := (hS x).mp hx
    by_cases hsucc : j + 1 < letterAt w i
    · exact ⟨_, hmember i (j + 1) hsucc, step_even_chain _ _⟩
    · have he : letterAt w i - 1 = j := by omega
      exact ⟨stateAt w i, hodd_member i, by rw [o.first_step, he]⟩
  have hinj := ((S.finite_toSet.surjOn_iff_bijOn_of_mapsTo hclosed).mp hsurj).injOn
  refine ⟨S, ⟨?_, ?_, hclosed, hinj⟩, o.injOn hprimitive, ?_⟩
  · intro x hx
    obtain ⟨i, _, j, _, rfl⟩ := (hS x).mp hx
    exact (hfloor (i + 1)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · intro x hx
    obtain ⟨i, _, j, _, rfl⟩ := (hS x).mp hx
    exact o.unit i j
  · intro i _
    exact ⟨hodd_member i, fun h => o.odd i (Nat.dvd_of_mod_eq_zero h)⟩

/-- The logarithmic charge at an odd state. -/
private noncomputable def charge (x : ℕ) : ℝ :=
  Real.log (1 + 1 / (3 * (x : ℝ)))

/-- A single affine row writes the logarithmic charge as a power gap and an endpoint difference. -/
private theorem charge_row {x y e : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : 2 ^ e * y = 3 * x + 1) :
    charge x = (e : ℝ) * Real.log 2 - Real.log 3 + (Real.log y - Real.log x) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hrow : (2 : ℝ) ^ e * (y : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast he
  have hid : 1 + 1 / (3 * (x : ℝ)) = (2 ^ e * (y : ℝ)) / (3 * (x : ℝ)) := by
    rw [hrow]
    field_simp
  rw [charge, hid, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hyR.ne', Real.log_pow,
    Real.log_mul (by norm_num) hxR.ne']
  ring

/-- Summing the letters indexed through a full lap gives the word's letter sum. -/
private theorem letter_sum (w : List ℕ) : ∑ i ∈ Finset.range w.length, letterAt w i = w.sum := by
  have h : (∑ i ∈ Finset.range w.length, w.getD i 0) = w.sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, ih, add_comm]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [letterAt, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

/-- One lap telescopes the individual row charges to the full logarithmic gap. -/
private theorem WordOrbit.charge_sum {w : List ℕ} (o : WordOrbit w) :
    (∑ i ∈ Finset.range w.length, charge (stateAt w i)) =
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  let f (i : ℕ) := Real.log (stateAt w i : ℝ)
  have hdiff (m : ℕ) : (∑ i ∈ Finset.range m, (f (i + 1) - f i)) = f m - f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hlast : f w.length = f 0 := by
    dsimp only [f]
    simp only [stateAt, List.rotate_length, List.rotate_zero]
  have hsum : (∑ i ∈ Finset.range w.length, (letterAt w i : ℝ)) = (w.sum : ℝ) := by
    exact_mod_cast letter_sum w
  have hpos (i : ℕ) : 0 < stateAt w i :=
    Nat.pos_of_ne_zero (fun hz => o.odd i (hz ▸ dvd_zero 2))
  calc
    _ = ∑ i ∈ Finset.range w.length,
        ((letterAt w i : ℝ) * Real.log 2 - Real.log 3 + (f (i + 1) - f i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact charge_row (hpos i) (hpos (i + 1)) (o.row i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdiff, hlast, sub_self, add_zero]

/-- The loss of reciprocal mass relative to two copies of the starting reciprocal. -/
private noncomputable def reciprocalLoss (x : ℕ) : ℝ :=
  2 / (x : ℝ) - 1 / (step x : ℝ)

/-- Reciprocal loss is nonnegative and at an odd source bounds four times the logarithmic charge. -/
private theorem reciprocal_loss (x : ℕ) (hx : 0 < x) :
    0 ≤ reciprocalLoss x ∧ (x % 2 ≠ 0 → 4 * charge x ≤ reciprocalLoss x) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases he : x % 2 = 0
  · have hs : 2 * step x = x := by
      rw [step, if_pos he]
      omega
    have hsR : 2 * (step x : ℝ) = (x : ℝ) := by exact_mod_cast hs
    have hyR : (0 : ℝ) < step x := by linarith only [hsR, hxR]
    have hInv : 1 / (step x : ℝ) = 2 / (x : ℝ) :=
      (div_eq_div_iff hyR.ne' hxR.ne').mpr (by linarith only [hsR])
    refine ⟨?_, fun ho => (ho he).elim⟩
    simp only [reciprocalLoss, hInv, sub_self, le_refl]
  · have hs : 2 * step x = 3 * x + 1 := by
      rw [step, if_neg he]
      omega
    have hsR : 2 * (step x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast hs
    have hyR : (0 : ℝ) < step x := by linarith only [hsR, hxR]
    have hInv : 1 / (step x : ℝ) ≤ 2 * (1 / (3 * (x : ℝ))) := by
      rw [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ hyR (by positivity)).mpr
      linarith only [hsR]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
    have hcharge : 0 ≤ charge x := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hscale : 2 / (x : ℝ) = 6 * (1 / (3 * (x : ℝ))) := by
      rw [← mul_div_assoc, mul_one]
      field_simp
      norm_num
    have hle : 4 * charge x ≤ reciprocalLoss x := by
      unfold charge reciprocalLoss
      linarith only [hlog, hInv, hscale]
    exact ⟨(mul_nonneg (by norm_num) hcharge).trans hle, fun _ => hle⟩

/-- The reciprocal losses of a finite shortcut permutation sum to its reciprocal mass. -/
private theorem population_loss {S : Finset ℕ} (hS : Population S) :
    (∑ x ∈ S, reciprocalLoss x) = ∑ x ∈ S, 1 / (x : ℝ) := by
  have hsub : S.image step ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hS.closed y hy
  have hcard : S.card ≤ (S.image step).card :=
    (Finset.card_image_of_injOn hS.inj).ge
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hperm : (∑ x ∈ S, 1 / (step x : ℝ)) = ∑ x ∈ S, 1 / (x : ℝ) := by
    calc
      _ = ∑ y ∈ S.image step, 1 / (y : ℝ) := (Finset.sum_image hS.inj).symm
      _ = _ := by rw [heq]
  have hscale : (∑ x ∈ S, 2 / (x : ℝ)) = 2 * ∑ x ∈ S, 1 / (x : ℝ) := by
    simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]
  simp only [reciprocalLoss, Finset.sum_sub_distrib, hperm, hscale]
  ring

/-- Four times the affine word's logarithmic gap is bounded by the reciprocal
mass of its ordinary shortcut population. -/
theorem word_mass (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ S : Finset ℕ, Population S ∧
      4 * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) ≤
        ∑ x ∈ S, 1 / (x : ℝ) := by
  obtain ⟨S, hS, hinj, hmember⟩ := word_population w hpositive hprimitive hgap hrotated hdiv
  have hsub : (Finset.range w.length).image (stateAt w) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (hmember i (Finset.mem_range.mp hi)).1
  have hpos {x : ℕ} (hx : x ∈ S) : 0 < x :=
    (by decide : 0 < 6148849664).trans_le (hS.floor x hx)
  refine ⟨S, hS, ?_⟩
  calc
    _ = ∑ i ∈ Finset.range w.length, 4 * charge (stateAt w i) := by
      rw [← Finset.mul_sum, (word_orbit w hpositive hgap hdiv).charge_sum]
    _ ≤ ∑ i ∈ Finset.range w.length, reciprocalLoss (stateAt w i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm, ho⟩ := hmember i (Finset.mem_range.mp hi)
      exact (reciprocal_loss _ (hpos hm)).2 ho
    _ = ∑ x ∈ (Finset.range w.length).image (stateAt w), reciprocalLoss x :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ S, reciprocalLoss x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => (reciprocal_loss x (hpos hx)).1)
    _ = _ := population_loss hS

end SyracuseDrift

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Separation at the ends of a repeated factor

Matching factors transport the difference of their entry states by a single
power-of-three to power-of-two ratio. The oddness of the two pairs of states
adds a factor of two to both separation bounds. This is the repeated-factor
divisibility argument of Theorem 3.7 of *Syracuse cycles of arbitrary
discrepancy width*.
-/

set_option autoImplicit false

namespace SyracuseFactors
open SyracuseCapacity (stateAt stateAt_step)

/-- Reducing a cut modulo the word length preserves its state. -/
private theorem state_mod (w : List ℕ) (i : ℕ) :
    stateAt w (i % w.length) = stateAt w i := by
  simp only [stateAt, List.rotate_mod]

/-- The exact row applies at every natural index when the letter is read cyclically. -/
private theorem cyclic_row (w : List ℕ) (hw : w ≠ [])
    (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) (i : ℕ) :
    2 ^ w.getD (i % w.length) 0 * stateAt w (i + 1) = 3 * stateAt w i + 1 := by
  have hp := List.length_pos_iff.mpr hw
  have hs : stateAt w (i % w.length + 1) = stateAt w (i + 1) := by
    rw [← state_mod w (i % w.length + 1), Nat.mod_add_mod, state_mod]
  have h := stateAt_step w hw hg hd (i % w.length) (Nat.mod_lt i hp)
  rwa [hs, state_mod] at h

/-- Composing exact rows multiplies their powers and gives their affine constant. -/
private theorem affine_rows (u : List ℕ) (x : ℕ → ℕ)
    (h : ∀ k (hk : k < u.length), 2 ^ u[k] * x (k + 1) = 3 * x k + 1) :
    2 ^ u.sum * x u.length = 3 ^ u.length * x 0 + syracuseAffineConstant u := by
  induction u generalizing x with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hhead := h 0 (by simp)
    change (2 : ℕ) ^ a * x 1 = 3 * x 0 + 1 at hhead
    have htail := ih (fun k => x (k + 1)) (fun k hk => by
      have hr := h (k + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.getElem_cons_succ] using hr)
    simp only [List.sum_cons, List.length_cons, syracuseAffineConstant]
    rw [pow_add, mul_assoc, htail]
    change 2 ^ a * (3 ^ u.length * x 1 + syracuseAffineConstant u) = _
    calc
      _ = 3 ^ u.length * (2 ^ a * x 1) + 2 ^ a * syracuseAffineConstant u := by ring
      _ = _ := by rw [hhead, pow_succ]; ring

/-- A factor of the rotated word connects the states at its two ends. -/
theorem factor_row (w : List ℕ) (hw : w ≠ [])
    (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (i t : ℕ) (ht : t ≤ w.length) :
    2 ^ ((w.rotate i).take t).sum * stateAt w (i + t) =
      3 ^ t * stateAt w i + syracuseAffineConstant ((w.rotate i).take t) := by
  let v := (w.rotate i).take t
  have hv : v.length = t := by
    simp only [v, List.length_take, List.length_rotate, min_eq_left ht]
  have hrows (k : ℕ) (hk : k < v.length) :
      2 ^ v[k] * stateAt w (i + (k + 1)) = 3 * stateAt w (i + k) + 1 := by
    have hp := List.length_pos_iff.mpr hw
    have hletter : v[k] = w.getD ((i + k) % w.length) 0 := by
      dsimp only [v]
      rw [List.getElem_take, List.getElem_rotate, Nat.add_comm k i,
        List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]
    rw [hletter, ← Nat.add_assoc]
    exact cyclic_row w hw hg hd (i + k)
  have ha := affine_rows v (fun k => stateAt w (i + k)) hrows
  simpa only [hv, Nat.add_zero] using ha

/-- Two ordered pairs of odd states in matching affine rows are separated by
twice the respective coprime multipliers. -/
private theorem ordered_distance {A B C F x y x' y' : ℕ}
    (hcop : Nat.Coprime A B) (hB : 0 < B) (hxy : x < y)
    (hxF : F ≤ x) (hx'F : F ≤ x')
    (hx : x % 2 ≠ 0) (hy : y % 2 ≠ 0) (hx' : x' % 2 ≠ 0) (hy' : y' % 2 ≠ 0)
    (hxrow : A * x' = B * x + C) (hyrow : A * y' = B * y + C) :
    F + 2 * A ≤ y ∧ F + 2 * B ≤ y' := by
  have hxy' : x' < y' := by
    apply Nat.lt_of_mul_lt_mul_left
    rw [hxrow, hyrow]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy hB) _
  have hdiff : A * (y' - x') = B * (y - x) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hxrow, hyrow,
      Nat.add_sub_add_right]
  have heven : 2 ∣ y - x := Nat.dvd_of_mod_eq_zero (by omega)
  have heven' : 2 ∣ y' - x' := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u, hu⟩ := heven
  obtain ⟨v, hv⟩ := heven'
  have hhalf : A * v = B * u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) by decide)
    calc
      _ = A * (2 * v) := by ring
      _ = B * (2 * u) := by rwa [← hu, ← hv]
      _ = _ := by ring
  have hAu : A ∣ u := hcop.dvd_of_dvd_mul_left ⟨v, hhalf.symm⟩
  have hBv : B ∣ v := hcop.symm.dvd_of_dvd_mul_left ⟨u, hhalf⟩
  have hA := Nat.le_of_dvd (show 0 < u by omega) hAu
  have hB' := Nat.le_of_dvd (show 0 < v by omega) hBv
  exact ⟨by omega, by omega⟩

/-- Equal factors at two distinct cuts force separation at both ends of the factors. -/
theorem separation (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ i j t : ℕ, i < j → j < w.length → 0 < t → t < w.length →
      (w.rotate i).take t = (w.rotate j).take t →
      6148849664 + 2 * 2 ^ ((w.rotate i).take t).sum ≤ max (stateAt w i) (stateAt w j) ∧
      6148849664 + 2 * 3 ^ t ≤ max (stateAt w (i + t)) (stateAt w (j + t)) := by
  obtain ⟨S, hS, hinj, hmember⟩ :=
    SyracuseDrift.word_population w hpositive hprimitive hgap hrotated hdiv
  intro i j t hij hj ht0 ht he
  have hi := hij.trans hj
  have hp := ht0.trans ht
  have hw := List.length_pos_iff.mp hp
  have hs (k : ℕ) : 6148849664 ≤ stateAt w k ∧ stateAt w k % 2 ≠ 0 := by
    obtain ⟨hm, ho⟩ := hmember (k % w.length) (Nat.mod_lt k hp)
    rw [← state_mod w k]
    exact ⟨hS.floor _ hm, ho⟩
  have hne : stateAt w i ≠ stateAt w j := by
    intro h
    exact (ne_of_lt hij) (hinj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) h)
  have hfirst := factor_row w hw hgap hdiv i t ht.le
  have hsecond := factor_row w hw hgap hdiv j t ht.le
  rw [← he] at hsecond
  have hcop : Nat.Coprime (2 ^ ((w.rotate i).take t).sum) (3 ^ t) :=
    (((by decide : Odd (3 : ℕ)).coprime_two_right).pow_right _).symm.pow_right _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hstart, hend⟩ := ordered_distance hcop (by positivity) hlt
      (hs i).1 (hs (i + t)).1 (hs i).2 (hs j).2 (hs (i + t)).2 (hs (j + t)).2 hfirst hsecond
    exact ⟨hstart.trans (le_max_right _ _), hend.trans (le_max_right _ _)⟩
  · obtain ⟨hstart, hend⟩ := ordered_distance hcop (by positivity) hgt
      (hs j).1 (hs (j + t)).1 (hs j).2 (hs i).2 (hs (j + t)).2 (hs (i + t)).2 hsecond hfirst
    exact ⟨hstart.trans (le_max_left _ _), hend.trans (le_max_left _ _)⟩

end SyracuseFactors

/-!
# Integral words and cyclic shifts

A full-lap instance of the factor row recovers exact divisibility at
each shift. The same discrepancy limit then applies to all states.
-/

set_option autoImplicit false

namespace SyracuseFactors

open SyracuseCapacity (stateAt)

/-- The primitive integral word hypotheses, separate from estimates on its period. -/
structure IntegralWord (w : List ℕ) : Prop where
  positive : ∀ a ∈ w, 0 < a
  primitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w
  gap : 3 ^ w.length < 2 ^ w.sum
  baseline : ∀ i : ℕ, i < w.length →
    6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i)
  divisible : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w

namespace IntegralWord

variable {w : List ℕ}

/-- The power gap rules out the empty word. -/
lemma nonempty (r : IntegralWord w) : w ≠ [] := by
  have hg := r.gap
  rintro rfl
  simp at hg

/-- A full lap gives the affine factorization for any chosen cut. -/
lemma exact_constant (r : IntegralWord w) (i : ℕ) :
    syracuseAffineConstant (w.rotate i) =
      (2 ^ w.sum - 3 ^ w.length) * stateAt w i := by
  have hrow := factor_row w r.nonempty r.gap r.divisible i w.length le_rfl
  have hperiod : stateAt w (i + w.length) = stateAt w i := by
    unfold stateAt
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  rw [List.take_of_length_le (List.length_rotate w i).le, (List.rotate_perm w i).sum_eq,
    hperiod] at hrow
  rw [Nat.sub_mul, hrow, Nat.add_sub_cancel_left]

/-- Starting at a different position preserves all five hypotheses. -/
theorem rotate (r : IntegralWord w) (d : ℕ) : IntegralWord (w.rotate d) := by
  have hp := List.length_pos_iff.mpr r.nonempty
  have hsum := (List.rotate_perm w d).sum_eq
  refine ⟨fun a ha => r.positive a (List.mem_rotate.mp ha), ?_, ?_, ?_, ?_⟩
  · intro k hk hlt he
    rw [List.length_rotate] at hlt
    apply r.primitive k hk hlt
    apply List.rotate_injective d
    change (w.rotate k).rotate d = w.rotate d
    rwa [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
  · rw [List.length_rotate, hsum]
    exact r.gap
  · intro i _
    rw [List.length_rotate, hsum, List.rotate_rotate, ← List.rotate_mod]
    exact r.baseline _ (Nat.mod_lt _ hp)
  · rw [List.length_rotate, hsum]
    exact ⟨_, r.exact_constant d⟩

/-- All rotated quotients are bounded by a common discrepancy estimate. -/
theorem state_bound (r : IntegralWord w) (L : ℕ)
    (h : ∀ i k : ℕ, k ≤ w.length →
      w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * L) (i : ℕ) :
    3 * (2 ^ w.sum - 3 ^ w.length) * stateAt w i ≤ w.length * 2^(w.sum + L) := by
  have hs := (List.rotate_perm w i).sum_eq
  have hcap := affine_cap (w.rotate i) L (r.rotate i).gap (by
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, hs]
    exact h i k hk.le)
  rw [r.exact_constant, List.length_rotate, hs, ← mul_assoc] at hcap
  exact hcap

end IntegralWord

end SyracuseFactors

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# Arithmetic scale for sparse cyclic edits

The edit budget bounds the number of bad cuts. A long factor remains after
accounting for them, and its ternary power exceeds the size bound in each
of the three ranges for the period.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Dividing the quadratic edit bound by the budget for one more factor gives
a linear inequality in the factor length. -/
private theorem edit_linear {p d t : ℕ} (hd : 25 * d ^ 2 ≤ 36 * p)
    (hp : p ≤ (d + 2) * (t + 1)) :
    25 * d ≤ 36 * t + 86 := by
  by_cases hs : d < 2
  · omega
  · have hpoly : (d - 2) * (d + 2) + 4 = d ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
      rw [Nat.add_sub_cancel_left]
      ring
    have hle : (d - 2) * (d + 2) ≤ d ^ 2 := by omega
    have hcancel : (d + 2) * (25 * (d - 2)) ≤ (d + 2) * (36 * (t + 1)) := by
      calc
        _ = 25 * ((d - 2) * (d + 2)) := by ring
        _ ≤ 25 * d ^ 2 := Nat.mul_le_mul_left _ hle
        _ ≤ 36 * p := hd
        _ ≤ 36 * ((d + 2) * (t + 1)) := Nat.mul_le_mul_left _ hp
        _ = _ := by ring
    have hbound := Nat.le_of_mul_le_mul_left hcancel (show 0 < d + 2 by omega)
    omega

/-- A short factor together with the linear edit bound gives a period cap. -/
private theorem period_cap {p d t T D : ℕ} (hd : 25 * d ≤ 36 * t + 86)
    (hp : p ≤ (d + 2) * (t + 1)) (ht : t < T)
    (hD : 36 * (T - 1) + 86 < 25 * (D + 1)) : p ≤ (D + 2) * T := by
  have hd' : d ≤ D := by omega
  exact hp.trans (Nat.mul_le_mul (by omega) (by omega))

/-- Raising to the twelfth power compares a dyadic power with a ternary power
using the fixed inequality `2^19 < 3^12`. -/
private theorem dyadic_lt_ternary {e t : ℕ} (ht : 0 < t) (he : 12 * e ≤ 19 * t) :
    (2 : ℕ) ^ e < 3 ^ t := by
  have hpow : ((2 : ℕ) ^ e) ^ 12 < (3 ^ t) ^ 12 := by
    calc
      _ = (2 : ℕ) ^ (12 * e) := by rw [← pow_mul, Nat.mul_comm e 12]
      _ ≤ (2 : ℕ) ^ (19 * t) := Nat.pow_le_pow_right (by decide) he
      _ = ((2 : ℕ) ^ 19) ^ t := pow_mul _ _ _
      _ < ((3 : ℕ) ^ 12) ^ t := Nat.pow_lt_pow_left (by decide) ht.ne'
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 12 t]
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.pow_le_pow_left h 12)) hpow)

/-- The doubling recurrence dominates this linear bound from exponent twenty onward. -/
private theorem linear_le_dyadic (r : ℕ) (hr : 20 ≤ r) :
    4000 * (r + 1) ≤ (2 : ℕ) ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 20 + (k + 1) = (20 + k) + 1 by omega, pow_succ]
    omega

/-- A period quadratic in a long factor length fits below a dyadic power of
one thousandth of that length. -/
private theorem quadratic_le_dyadic {p t : ℕ} (ht : 500000 ≤ t)
    (hp : p ≤ 2 * (t + 1) ^ 2) : p ≤ 2 ^ (t / 1000) := by
  let r := t / 2000
  have hr : 20 ≤ r := by dsimp only [r]; omega
  have hnext : t + 1 ≤ 2000 * (r + 1) := by dsimp only [r]; omega
  have hindex : 2 * r ≤ t / 1000 := by dsimp only [r]; omega
  calc
    _ ≤ 2 * (t + 1) ^ 2 := hp
    _ ≤ 2 * (2000 * (r + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnext 2)
    _ = (2 * 2000 ^ 2) * (r + 1) ^ 2 := by ring
    _ ≤ 4000 ^ 2 * (r + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = (4000 * (r + 1)) ^ 2 := by rw [mul_pow]
    _ ≤ ((2 : ℕ) ^ r) ^ 2 := Nat.pow_le_pow_left (linear_le_dyadic r hr) 2
    _ = (2 : ℕ) ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm r 2]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hindex

/-- The square-root edit budget allows a positive factor length that fits
strictly inside the lap and has a ternary power above the required size bound. -/
theorem edit_scale (p d : ℕ) (hp : 190537 ≤ p) (hd : 25 * d ^ 2 ≤ 36 * p) :
    ∃ t : ℕ, 0 < t ∧ (d + 2) * t < p ∧
      ((p < 2 ^ 23 ∧ p * 2 ^ (d + 1 + 24) < 3 ^ t) ∨
        (p < 2 ^ 39 ∧ p * 2 ^ (d + 1 + 42) < 3 ^ t) ∨
        p ^ 76 * 2 ^ (d + 1 + 101) < 3 ^ t) := by
  let t := (p - 1) / (d + 2)
  have hmul : (d + 2) * t ≤ p - 1 := by
    exact (Nat.mul_comm _ _).le.trans (Nat.div_mul_le_self (p - 1) (d + 2))
  have hfit : (d + 2) * t < p := by omega
  have hup : p ≤ (d + 2) * (t + 1) := by
    have hh : (p - 1) / (d + 2) < t + 1 := Nat.lt_succ_self t
    have hnext := (Nat.div_lt_iff_lt_mul (show 0 < d + 2 by omega)).mp hh
    rw [Nat.mul_comm (t + 1)] at hnext
    omega
  have hline := edit_linear hd hup
  have ht360 : 360 ≤ t := by
    by_contra! hs
    have hcap := period_cap (D := 520) hline hup hs (by norm_num)
    omega
  have htpos : 0 < t := by omega
  refine ⟨t, htpos, hfit, ?_⟩
  by_cases hsmall : p < 2 ^ 23
  · refine Or.inl ⟨hsmall, ?_⟩
    calc
      _ ≤ (2 : ℕ) ^ 23 * 2 ^ (d + 1 + 24) := Nat.mul_le_mul_right _ hsmall.le
      _ = (2 : ℕ) ^ (d + 1 + 24 + 23) := by rw [← pow_add, Nat.add_comm 23]
      _ < _ := dyadic_lt_ternary htpos (by omega)
  · by_cases hmedium : p < 2 ^ 39
    · have htThousand : 1000 ≤ t := by
        by_contra! hs
        have hcap := period_cap (D := 1442) hline hup hs (by norm_num)
        have hlarge : (2 : ℕ) ^ 23 ≤ p := le_of_not_gt hsmall
        norm_num at hlarge
        omega
      refine Or.inr (Or.inl ⟨hmedium, ?_⟩)
      calc
        _ ≤ (2 : ℕ) ^ 39 * 2 ^ (d + 1 + 42) := Nat.mul_le_mul_right _ hmedium.le
        _ = (2 : ℕ) ^ (d + 1 + 42 + 39) := by rw [← pow_add, Nat.add_comm 39]
        _ < _ := dyadic_lt_ternary htpos (by omega)
    · have htLarge : 500000 ≤ t := by
        by_contra! hs
        have hcap := period_cap (D := 720002) hline hup hs (by norm_num)
        have hlarge : (2 : ℕ) ^ 39 ≤ p := le_of_not_gt hmedium
        norm_num at hlarge
        omega
      have hquad : p ≤ 2 * (t + 1) ^ 2 := by
        calc
          _ ≤ (d + 2) * (t + 1) := hup
          _ ≤ (2 * (t + 1)) * (t + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have hclock := quadratic_le_dyadic htLarge hquad
      refine Or.inr (Or.inr ?_)
      calc
        _ ≤ ((2 : ℕ) ^ (t / 1000)) ^ 76 * 2 ^ (d + 1 + 101) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hclock 76)
        _ = (2 : ℕ) ^ ((t / 1000) * 76 + (d + 1 + 101)) := by rw [← pow_mul, ← pow_add]
        _ < _ := dyadic_lt_ternary htpos (by omega)

end SyracuseFactors

/-!
# A length at which repeated factors violate the height bound

A small number of edits would supply a length with many undisturbed
starts. For the same length the dyadic gap forces the affine upper
bound below what even one repeated factor would require.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Clear the common dyadic denominator and transfer the scale estimate. -/
private lemma scale_transfer {H p d t M : ℕ} (hg : 3^p < 2^H)
    (hpow : 2^H ≤ M * (2^H - 3^p)) (hb : p * 2^(d+1) * M < 3^t) :
    p * 2^(H+(d+1)) < (2^H - 3^p) * 3^t := by
  calc
    _ = p * 2^(d+1) * 2^H := by rw [pow_add]; ring
    _ ≤ p * 2^(d+1) * (M * (2^H - 3^p)) := Nat.mul_le_mul_left _ hpow
    _ = (2^H - 3^p) * (p * 2^(d+1) * M) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hb (Nat.sub_pos_of_lt hg)

/-- A repetition length with a strict capacity deficit. -/
theorem length_for_edits (H p d : ℕ) (hp : 190537 ≤ p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2:ℝ)^100 * (p:ℝ)^75) < SyracuseCapacity.excess H p)
    (hd : 25*d^2 ≤ 36*p) :
    ∃ t : ℕ, 0 < t ∧ (d+2)*t < p ∧ p * 2^(H+(d+1)) < (2^H - 3^p) * 3^t := by
  obtain ⟨t, ht, hfit, hclock⟩ := edit_scale p d hp hd
  obtain ⟨hshort, hmid, hlong⟩ := dyadic_gap H p (by omega) hg hsep
  refine ⟨t, ht, hfit, ?_⟩
  rcases hclock with ⟨hp', h⟩ | ⟨hp', h⟩ | h
  · apply scale_transfer hg (hshort hp')
    rwa [mul_assoc, ← pow_add]
  · apply scale_transfer hg (hmid hp')
    rwa [mul_assoc, ← pow_add]
  · apply scale_transfer hg hlong
    rw [show p * 2^(d+1) * (2^101 * p^75) = p^76 * 2^(d+1+101) by
      rw [pow_add 2 (d+1) 101, show p^76 = p^75 * p by rw [← pow_succ]]
      ring]
    exact h

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Repeated factors in sparsely edited mechanical words

Consider the starts whose factors do not wrap. Each edited letter excludes
at most one start per offset. When the clean starts outnumber the mechanical
scores, two of them have equal factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- A dirty start can be identified by one edit and the offset at which it occurs. -/
private theorem dirty_card_le (edits starts : Finset ℕ) (t : ℕ) :
    ((starts.filter (fun i => ¬ ∀ k ∈ Finset.range t, i + k ∉ edits)).card) ≤ edits.card * t := by
  classical
  let dirty := starts.filter (fun i => ¬ ∀ k ∈ Finset.range t, i + k ∉ edits)
  change dirty.card ≤ edits.card * t
  have hhit (i : ℕ) (hi : i ∈ dirty) : ∃ k, k ∈ Finset.range t ∧ i + k ∈ edits := by
    by_contra hnone
    apply (Finset.mem_filter.mp hi).2
    intro k hk hke
    exact hnone ⟨k, hk, hke⟩
  let offset (i : ℕ) := if hi : i ∈ dirty then Classical.choose (hhit i hi) else 0
  have hoffset (i : ℕ) (hi : i ∈ dirty) : offset i ∈ Finset.range t ∧ i + offset i ∈ edits := by
    simp only [offset, dif_pos hi]
    exact Classical.choose_spec (hhit i hi)
  have hcard : (edits ×ˢ Finset.range t).card = edits.card * t := by
    simp only [Finset.card_product, Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => (i + offset i, offset i))
  · intro i hi
    obtain ⟨hr, he⟩ := hoffset i hi
    exact Finset.mem_product.mpr ⟨he, hr⟩
  · intro i _ j _ he
    have hs : i + offset i = j + offset j := congrArg Prod.fst he
    have ho : offset i = offset j := congrArg Prod.snd he
    omega

/-- In a window without wrap, the letters at each offset are the letters of the rotated prefix. -/
private theorem take_rotate_eq_of_getD {w : List ℕ} {t i j : ℕ}
    (hi : i + t ≤ w.length) (hj : j + t ≤ w.length)
    (hletters : ∀ k < t, w.getD (i + k) 0 = w.getD (j + k) 0) :
    (w.rotate i).take t = (w.rotate j).take t := by
  have hlen (l : ℕ) : ((w.rotate l).take t).length = t := by
    rw [List.length_take, List.length_rotate, min_eq_left (show t ≤ w.length by omega)]
  apply List.ext_getElem ((hlen i).trans (hlen j).symm)
  intro k hki _
  have hk : k < t := by rwa [hlen i] at hki
  have hil : i + k < w.length := by omega
  have hjl : j + k < w.length := by omega
  have heq := hletters k hk
  simpa only [List.getElem_take, List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k j,
    Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl, List.getD_eq_getElem w 0 hil,
    List.getD_eq_getElem w 0 hjl] using heq

/-- A small edit count forces two equal factors of length `t` at distinct starts. -/
theorem repeated_of_edits (w : List ℕ) (t : ℕ) (ht : 0 < t)
    (hsmall : (((Finset.range w.length).filter (fun i =>
      w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card + 2) * t <
      w.length) :
    ∃ i j : ℕ, i < j ∧ j < w.length ∧ (w.rotate i).take t = (w.rotate j).take t := by
  classical
  let edits := (Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ mechanicalLetter w.length w.sum i)
  let starts := Finset.range (w.length - t + 1)
  let good (i : ℕ) := ∀ k ∈ Finset.range t, i + k ∉ edits
  let clean := starts.filter good
  have hbudget : edits.card * t + 2 * t < w.length := by
    change (edits.card + 2) * t < w.length at hsmall
    simpa only [add_mul] using hsmall
  have hlen : t ≤ w.length := by omega
  have hp : 0 < w.length := by omega
  have hparts := Finset.card_filter_add_card_filter_not (s := starts) good
  have hbad : (starts.filter (fun i => ¬ good i)).card ≤ edits.card * t :=
    dirty_card_le edits starts t
  have hmany : t + 1 < clean.card := by
    change clean.card + (starts.filter (fun i => ¬ good i)).card = starts.card at hparts
    change clean.card + (starts.filter (fun i => ¬ good i)).card =
      (Finset.range (w.length - t + 1)).card at hparts
    rw [Finset.card_range] at hparts
    omega
  let score := mechanicalScore w.length w.sum t
  have hmap : Set.MapsTo score (clean : Set ℕ) (Finset.range (t + 1) : Set ℕ) := by
    intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mechanicalScore_le _ _ _ _ hp))
  have hnotinj : ¬ Set.InjOn score (clean : Set ℕ) := by
    intro hinj
    have hcard := Finset.card_le_card_of_injOn score hmap hinj
    rw [Finset.card_range] at hcard
    exact (not_lt_of_ge hcard) hmany
  have hpair : ∃ i ∈ clean, ∃ j ∈ clean, i ≠ j ∧ score i = score j := by
    by_contra hnone
    apply hnotinj
    intro i hi j hj heq
    by_contra hne
    exact hnone ⟨i, hi, j, hj, hne, heq⟩
  have hfit {i : ℕ} (hi : i ∈ clean) : i + t ≤ w.length := by
    have hs : i < w.length - t + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have hletter {i k : ℕ} (hi : i ∈ clean) (hk : k < t) :
      w.getD (i + k) 0 = mechanicalLetter w.length w.sum (i + k) := by
    have hil : i + k < w.length := by have := hfit hi; omega
    by_contra hbadLetter
    exact (Finset.mem_filter.mp hi).2 k (Finset.mem_range.mpr hk)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, hbadLetter⟩)
  have hmatch {i j : ℕ} (hi : i ∈ clean) (hj : j ∈ clean) (heq : score i = score j) :
      (w.rotate i).take t = (w.rotate j).take t := by
    apply take_rotate_eq_of_getD (hfit hi) (hfit hj)
    intro k hk
    rw [hletter hi hk, hletter hj hk]
    exact mechanicalLetter_eq_of_score hp heq hk
  obtain ⟨i, hi, j, hj, hne, heq⟩ := hpair
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, by have := hfit hj; omega, hmatch hi hj heq⟩
  · exact ⟨j, i, hji, by have := hfit hi; omega, hmatch hj hi heq.symm⟩

end SyracuseFactors

/-!
# Square-root separation from the mechanical valuation word

If there are few mismatches, there are two identical clean factors
long enough to force a large endpoint. The same mismatch estimate
limits every endpoint via the complementary arc and the affine formula.
-/

set_option autoImplicit false

namespace SyracuseFactors

open SyracuseCapacity (stateAt excess)

/-- A common factor forces a large endpoint, while the number of edits
bounds all endpoints from above. -/
theorem IntegralWord.repeated_bound {w : List ℕ} (r : IntegralWord w)
    (hmean : w.sum < 2 * w.length) (t : ℕ) (ht : 0 < t)
    (hfit : (edits w+2)*t < w.length) :
    (2^w.sum - 3^w.length) * 3^t ≤ w.length * 2^(w.sum+(edits w+1)) := by
  obtain ⟨i, j, hij, hj, he⟩ := repeated_of_edits w t ht hfit
  have ht' : t < w.length := lt_of_le_of_lt
    (Nat.le_mul_of_pos_left t (by omega : 0 < edits w + 2)) hfit
  have hsep := (separation w r.positive r.primitive r.gap r.baseline r.divisible
    i j t hij hj ht ht' he).2
  have hm : 3^t ≤ max (stateAt w (i+t)) (stateAt w (j+t)) := by omega
  have hstate := r.state_bound (edits w+1) (edit_prefix_bound w r.positive hmean)
  have htop : 3 * (2^w.sum - 3^w.length) * max (stateAt w (i+t)) (stateAt w (j+t))
      ≤ w.length * 2^(w.sum+(edits w+1)) := by
    rcases le_total (stateAt w (i+t)) (stateAt w (j+t)) with h | h
    · rw [max_eq_right h]
      exact hstate _
    · rw [max_eq_left h]
      exact hstate _
  exact (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) hm).trans htop

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma positive_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- A lower bound on the squared Hamming distance for a single choice of origin. -/
theorem IntegralWord.many_edits {w : List ℕ} (r : IntegralWord w)
    (hp : 190537 ≤ w.length) (hmean : w.sum < 2 * w.length) :
    36 * w.length < 25 * (edits w)^2 := by
  by_contra! hd
  have hs := positive_separation (List.length_pos_iff.mpr r.nonempty) r.gap
  obtain ⟨t, ht, hfit, hsmall⟩ := length_for_edits _ _ _ hp r.gap hs hd
  exact (r.repeated_bound hmean t ht hfit).not_gt hsmall

end SyracuseFactors

/-- Every rotation is separated from the mechanical word of the same slope
by a Hamming distance strictly greater than six fifths of the square root of the period. -/
theorem syracuse_cycle_mechanical_distance (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 190537 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hmean : w.sum < 2 * w.length)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2 := by
  intro d
  have r : SyracuseFactors.IntegralWord w := ⟨hpositive, hprimitive, hgap, hrotated, hdiv⟩
  have hs := (List.rotate_perm w d).sum_eq
  have h := (r.rotate d).many_edits (by rwa [List.length_rotate])
    (by rwa [List.length_rotate, hs])
  simpa only [SyracuseFactors.edits, List.length_rotate, hs] using h

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 190537 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hmean : w.sum < 2 * w.length)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2 :=
  syracuse_cycle_mechanical_distance w hpositive hlength hprimitive hgap hmean hrotated hdiv
