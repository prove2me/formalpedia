-- Prove2me | solution 1 for syracuse_rotated_baseline_nondivisibility_at_most_18_minima
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T20:18:22.083479+00:00
-- url     : https://prove2.me/submissions/cfad695d-a665-4e97-95f5-ae5105645a97

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation

/- Word-realization lemmas adapted from the project’s WordRealization.lean
   (a3a13a7cb543ccbc29d83fe91aaa68f59fa13874); no shortcut-map import. -/


namespace CycleMinima
open scoped BigOperators

lemma word_constant_append (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
      simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
      rw [ih, pow_add, pow_add]
      ring

lemma word_constant_pos (w : List ℕ) (hw : w ≠ []) : 0 < syracuseAffineConstant w := by
  cases w with
  | nil => contradiction
  | cons a w => simp only [syracuseAffineConstant]; positivity

lemma word_constant_odd (w : List ℕ) (hw : w ≠ [])
    (hpositive : ∀ a ∈ w, 0 < a) : Odd (syracuseAffineConstant w) := by
  cases w with
  | nil => contradiction
  | cons a w =>
      have ha : 0 < a := hpositive a (by simp)
      have htwo : Even ((2 : ℕ) ^ a) := even_two.pow_of_ne_zero (by omega)
      exact (show Odd ((3 : ℕ) ^ w.length) from (by decide : Odd (3 : ℕ)).pow).add_even
        (htwo.mul_right _)

lemma word_gap_odd (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : 0 < w.sum := by
    by_contra h; have hz : w.sum = 0 := by omega
    simp [hz] at hgap
  rw [Nat.odd_sub' hgap.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero (by omega))

lemma word_rotation_balance (a : ℕ) (w : List ℕ) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) + 3 ^ (a :: w).length =
      3 * syracuseAffineConstant (a :: w) + 2 ^ (a :: w).sum := by
  simp only [List.rotate_cons_succ, List.rotate_zero, word_constant_append,
    List.sum_cons, List.length_cons, syracuseAffineConstant,
    List.length_nil, pow_zero, mul_zero, add_zero]
  rw [pow_add, pow_succ]
  ring

lemma word_rotation_row (a : ℕ) (w : List ℕ)
    (hgap : 3 ^ (a :: w).length < 2 ^ (a :: w).sum) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) =
      3 * syracuseAffineConstant (a :: w) + (2 ^ (a :: w).sum - 3 ^ (a :: w).length) := by
  have h := word_rotation_balance a w
  omega

lemma word_rotation_dvd_one (w : List ℕ) (hw : w ≠ [])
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

lemma word_rotation_dvd (w : List ℕ) (hw : w ≠ [])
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

/-- The canonical candidate state for a word with a positive power gap. -/
def wordState (w : List ℕ) : ℕ := syracuseAffineConstant w / (2 ^ w.sum - 3 ^ w.length)

lemma word_state_factor (w : List ℕ)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (2 ^ w.sum - 3 ^ w.length) * wordState w = syracuseAffineConstant w := by
  exact Nat.mul_div_cancel' hdiv

lemma word_state_pos (w : List ℕ) (hw : w ≠ [])
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    0 < wordState w := by
  have h := word_state_factor w hdiv
  have hp := word_constant_pos w hw
  nlinarith

lemma word_state_odd (w : List ℕ) (hw : w ≠ [])
    (hpositive : ∀ a ∈ w, 0 < a)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    Odd (wordState w) := by
  have h := word_constant_odd w hw hpositive
  rw [← word_state_factor w hdiv] at h
  exact Nat.Odd.of_mul_right h

lemma word_state_row (w : List ℕ) (hw : w ≠ [])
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

lemma word_head_rotate (w : List ℕ) (d : ℕ) (hd : d < w.length) :
    (w.rotate d).head! = w[d] := by
  rw [List.head!_eq_head?_getD, List.head?_rotate hd, List.getElem?_eq_getElem hd]
  rfl


/-- The canonical state with the original word's denominator at every cut. -/
def xAt (w : List ℕ) (d : ℕ) : ℕ :=
  syracuseAffineConstant (w.rotate d) / (2 ^ w.sum - 3 ^ w.length)

lemma xAt_eq_wordState_rotate (w : List ℕ) (d : ℕ) :
    xAt w d = wordState (w.rotate d) := by
  simp only [xAt, wordState, List.length_rotate, (List.rotate_perm w d).sum_eq]

lemma xAt_pos_odd (w : List ℕ) (hw : w ≠ [])
    (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) (d : ℕ) :
    0 < xAt w d ∧ Odd (xAt w d) := by
  have hne : w.rotate d ≠ [] := by simpa using hw
  have hp : ∀ a ∈ w.rotate d, 0 < a := by simpa only [List.mem_rotate] using hpositive
  have hrot : (2 ^ (w.rotate d).sum - 3 ^ (w.rotate d).length) ∣
      syracuseAffineConstant (w.rotate d) := by
    simpa only [List.length_rotate, (List.rotate_perm w d).sum_eq]
      using word_rotation_dvd w hw hgap hdiv d
  rw [xAt_eq_wordState_rotate]
  exact ⟨word_state_pos _ hne hrot, word_state_odd _ hne hp hrot⟩

lemma xAt_row (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (d : ℕ) (hd : d < w.length) :
    2 ^ (w.getD d 0) * xAt w ((d + 1) % w.length) = 3 * xAt w d + 1 := by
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
  rw [hget, xAt_eq_wordState_rotate, xAt_eq_wordState_rotate]
  by_cases h : d + 1 < w.length
  · rwa [Nat.mod_eq_of_lt h]
  · have he : d + 1 = w.length := by omega
    rw [he, Nat.mod_self, List.rotate_zero]
    rwa [he, List.rotate_length] at hr


/-- A run is encoded by the number of ones before its exit label. -/
abbrev Chunk := ℕ × ℕ

def chunkWord (c : Chunk) : List ℕ := List.replicate c.1 1 ++ [c.2]

lemma chunk_length (c : Chunk) : (chunkWord c).length = c.1 + 1 := by
  simp [chunkWord]

lemma chunk_sum (c : Chunk) : (chunkWord c).sum = c.1 + c.2 := by
  simp [chunkWord, List.sum_replicate]

lemma chunk_filter (c : Chunk) (he : 2 ≤ c.2) :
    ((chunkWord c).filter (fun a => 2 ≤ a)).length = 1 := by
  rcases c with ⟨k,e⟩
  have hone (j : ℕ) : (List.replicate j (1 : ℕ)).filter (fun a => 2 ≤ a) = [] := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih]
  simp [chunkWord, hone, he]

lemma chunks_of_terminal_exit (u : List ℕ) (e : ℕ) (he : 2 ≤ e)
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

lemma chunks_totals (cs : List Chunk) (he : ∀ c ∈ cs, 2 ≤ c.2) :
    (cs.flatMap chunkWord).length = (cs.map (fun c => c.1+1)).sum ∧
    (cs.flatMap chunkWord).sum = (cs.map (fun c => c.1+c.2)).sum ∧
    ((cs.flatMap chunkWord).filter (fun a => 2 ≤ a)).length = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hl, hs, hf⟩ := ih (fun j hj => he j (by simp [hj]))
    have hc := chunk_filter c (he c (by simp))
    simp [chunk_length, chunk_sum, hl, hs, hf, hc, List.sum_append, Nat.add_comm]

lemma exit_exists (w : List ℕ) (hp : ∀ a ∈ w, 0 < a)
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

lemma circular_chunks (w : List ℕ) (hp : ∀ a ∈ w, 0 < a)
    (hg : 3 ^ w.length < 2 ^ w.sum) :
    ∃ d : ℕ, ∃ c : Chunk, ∃ cs : List Chunk,
      (c :: cs).flatMap chunkWord = w.rotate d ∧
      (∀ j ∈ c :: cs, 2 ≤ j.2) ∧
      ((c :: cs).map (fun j => j.1+1)).sum = w.length ∧
      ((c :: cs).map (fun j => j.1+j.2)).sum = w.sum ∧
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
  obtain ⟨hl,hs,hcount⟩ := chunks_totals (c :: cs) hec
  rw [hf] at hl hs hcount
  exact ⟨(u ++ [e]).length, c, cs, hf, hec,
    hl.symm.trans (List.length_rotate _ _),
    hs.symm.trans (List.rotate_perm _ _).sum_eq,
    hcount.symm.trans ((List.rotate_perm _ _).filter _).length_eq⟩


/-- A path is a stack of exact affine rows, with no dynamical-map dependency. -/
def Rows : ℕ → List ℕ → ℕ → Prop
  | x, [], z => x = z
  | x, a :: as, z => ∃ y : ℕ, 2 ^ a * y = 3 * x + 1 ∧ Rows y as z

lemma rows_append (x z : ℕ) (u v : List ℕ) :
    Rows x (u ++ v) z ↔ ∃ y, Rows x u y ∧ Rows y v z := by
  induction u generalizing x with
  | nil => simp [Rows]
  | cons a u ih =>
    simp only [List.cons_append, Rows, ih]
    constructor
    · rintro ⟨s, hs, y, hsy, hy⟩
      exact ⟨y, ⟨s,hs,hsy⟩, hy⟩
    · rintro ⟨y, ⟨s,hs,hsy⟩, hy⟩
      exact ⟨s, hs, y, hsy, hy⟩

lemma rows_of_indexed (xs : ℕ → ℕ) (l : List ℕ) (t : ℕ)
    (h : ∀ j (hj : j < l.length), 2 ^ l[j] * xs (t+j+1) = 3 * xs (t+j) + 1) :
    Rows (xs t) l (xs (t+l.length)) := by
  induction l generalizing t with
  | nil => simp [Rows]
  | cons a l ih =>
    have h0 := h 0 (by simp)
    change 2^a * xs (t+1) = 3*xs t+1 at h0
    refine ⟨xs (t+1), h0, ?_⟩
    have hr := ih (t+1) (fun j hj => by
      have hs := h (j+1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs)
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

lemma rows_canonical_cycle (w : List ℕ) (hw : w ≠ [])
    (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    Rows (xAt w 0) w (xAt w 0) := by
  have hperiod (j : ℕ) : xAt w (j % w.length) = xAt w j := by
    simp only [xAt, List.rotate_mod]
  have h := rows_of_indexed (xAt w) w 0 (fun j hj => by
    have hs := xAt_row w hw hg hd j hj
    simpa only [List.getD_eq_getElem w 0 hj, hperiod, Nat.zero_add] using hs)
  simpa [xAt, List.rotate_length] using h

/-- Exact shortcut formula without division or truncated subtraction. -/
lemma chunk_row (k e n z : ℕ) (he : 2 ≤ e)
    (h : Rows n (chunkWord (k,e)) z) :
    2 ^ (k+1) * (2 ^ (e-1) * z + 1) = 3 ^ (k+1) * (n+1) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨y,hy,hyz⟩ := h
    change y = z at hyz
    subst y
    have hf : 2 * 2 ^ (e-1) = (2 : ℕ)^e := by
      rw [mul_comm, ← pow_succ, show e-1+1=e by omega]
    calc
      _ = (2 * 2 ^ (e-1)) * z + 2 := by ring
      _ = _ := by rw [hf,hy]; ring
  | succ k ih =>
    have hr : Rows n (1 :: chunkWord (k,e)) z := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨y,hy,hyz⟩ := hr
    have hy' : 2 * (y+1) = 3 * (n+1) := by
      norm_num at hy
      omega
    calc
      _ = 2 * (2 ^ (k+1) * (2 ^ (e-1) * z + 1)) := by rw [pow_succ _ (k+1)]; ring
      _ = 2 * (3 ^ (k+1) * (y+1)) := by rw [ih y hyz]
      _ = 3 ^ (k+1) * (2 * (y+1)) := by ring
      _ = _ := by rw [hy', pow_succ _ (k+1)]; ring

lemma chunk_exact_odd_length (k e n z : ℕ) (he : 2 ≤ e)
    (h : Rows n (chunkWord (k,e)) z) :
    (n+1).factorization 2 = k+1 := by
  have hv := congrArg (fun n : ℕ => n.factorization 2) (chunk_row k e n z he h)
  beta_reduce at hv
  have hev : Even ((2 : ℕ)^(e-1)) := even_two.pow_of_ne_zero (by omega)
  have ho : Odd (2^(e-1)*z+1) :=
    by simpa [add_comm] using (by decide : Odd (1 : ℕ)).add_even (hev.mul_right z)
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at hv
  rw [Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,
      Nat.factorization_eq_zero_of_not_dvd (show Odd ((3 : ℕ)^(k+1)) from
        (by decide : Odd (3 : ℕ)).pow).not_two_dvd_nat] at hv
  simpa using hv.symm


noncomputable def logHeight (x : ℕ) : ℝ := Real.log ((x : ℝ)+1) / Real.log 2
noncomputable def growthRatio : ℝ := 485 / 306

lemma log_ratio_lt_growth :
    Real.log 3 / Real.log 2 < growthRatio := by
  have hnat : (3 : ℕ)^306 < 2^485 := by
    rw [show 306 = 153 + 153 by decide, show 485 = 242 + 243 by decide, pow_add, pow_add]
    decide
  have hreal : (3 : ℝ)^306 < 2^485 := by exact_mod_cast hnat
  have hleft : (3 : ℝ)^306 ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (by positivity)
  have hright : (2 : ℝ)^485 ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (by positivity)
  have hlog := Real.strictMonoOn_log hleft hright hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  unfold growthRatio
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  have hscaled : Real.log 3 < (485 * Real.log 2) / 306 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 306)).2
    simpa [mul_comm] using hlog
  calc
    Real.log 3 < (485 * Real.log 2) / 306 := hscaled
    _ = 485 / 306 * Real.log 2 := by ring

lemma logHeight_nonneg (n : ℕ) : 0 ≤ logHeight n := by
  unfold logHeight
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_nonneg (Real.log_nonneg h) (Real.log_pos (by norm_num)).le

lemma chunk_capacity (k e n z : ℕ) (he : 2 ≤ e)
    (h : Rows n (chunkWord (k,e)) z) :
    (k+1 : ℝ) ≤ logHeight n := by
  let a := k+1
  have ha : a ≤ (n+1).factorization 2 := (chunk_exact_odd_length k e n z he h).ge
  have hd : 2^a ∣ n+1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 ha
  have hn : (2 : ℝ)^a ≤ (n : ℝ)+1 := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < n+1) hd
  have hm := Real.strictMonoOn_log.monotoneOn (show (2 : ℝ)^a ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (n : ℝ)+1 ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hn
  rw [Real.log_pow] at hm
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  simpa [a] using hm

lemma chunk_growth (k e n z : ℕ) (he : 2 ≤ e)
    (h : Rows n (chunkWord (k,e)) z) :
    logHeight z ≤ growthRatio * logHeight n := by
  let a := k+1
  have hr : (2 : ℝ)^a * ((2 : ℝ)^(e-1) * (z : ℝ) + 1) =
      (3 : ℝ)^a * ((n : ℝ)+1) := by exact_mod_cast chunk_row k e n z he h
  have hedge : (z : ℝ) + 1 ≤ (2 : ℝ)^(e-1)*(z : ℝ) + 1 := by
    have hp : (1 : ℝ) ≤ (2 : ℝ)^(e-1) := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) z)]
  have hz : (z : ℝ)+1 ≤ (3/2 : ℝ)^a*((n : ℝ)+1) := by
    rw [div_pow, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm ((z : ℝ)+1), ← hr]
    exact mul_le_mul_of_nonneg_left hedge (by positivity)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := Real.strictMonoOn_log.monotoneOn (show (z : ℝ)+1 ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (3/2 : ℝ)^a*((n : ℝ)+1) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hz
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num)] at hm
  have hα : 0 ≤ Real.log 3 / Real.log 2 - 1 := by
    have hh := Real.strictMonoOn_log.monotoneOn (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ≤ 3)
    have := (le_div_iff₀ hb).2 (by simpa using hh : (1 : ℝ) * Real.log 2 ≤ Real.log 3)
    linarith
  have hm' : logHeight z ≤ (a : ℝ)*(Real.log 3 / Real.log 2 - 1)+logHeight n := by
    unfold logHeight
    apply (div_le_iff₀ hb).2
    calc
      Real.log ((z : ℝ) + 1) ≤ (a : ℝ)*(Real.log 3 - Real.log 2) + Real.log ((n : ℝ)+1) := hm
      _ = _ := by field_simp
  calc
    _ ≤ (a : ℝ)*(Real.log 3 / Real.log 2 - 1)+logHeight n := hm'
    _ ≤ logHeight n*(Real.log 3 / Real.log 2 - 1)+logHeight n := by
      gcongr
      simpa [a] using chunk_capacity k e n z he h
    _ = (Real.log 3 / Real.log 2) * logHeight n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right log_ratio_lt_growth.le (logHeight_nonneg n)

def geomCapacity (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 1 + r * geomCapacity r j

lemma geomCapacity_nonneg (r : ℝ) (hr : 0 ≤ r) (j : ℕ) : 0 ≤ geomCapacity r j := by
  induction j with
  | zero => simp [geomCapacity]
  | succ j ih => exact add_nonneg zero_le_one (mul_nonneg hr ih)

/-- Suffix capacity, abstracting the per-run successor and capacity bounds. -/
lemma suffix_capacity (r : ℝ) (hr : 0 ≤ r) (u q : ℕ → ℝ) (j : ℕ)
    (hg : ∀ i < j, u (i+1) ≤ r * u i) (hc : ∀ i < j, q i ≤ u i) :
    (∑ i ∈ Finset.range j, q i) ≤ geomCapacity r j * u 0 := by
  induction j generalizing u q with
  | zero => simp [geomCapacity]
  | succ j ih =>
    rw [Finset.sum_range_succ', geomCapacity]
    have ht := ih (fun i => u (i+1)) (fun i => q (i+1))
      (fun i hi => hg (i+1) (by omega)) (fun i hi => hc (i+1) (by omega))
    have hu := mul_le_mul_of_nonneg_left (hg 0 (by omega)) (geomCapacity_nonneg r hr j)
    have hzero := hc 0 (by omega)
    calc
      _ ≤ geomCapacity r j * u 1 + u 0 := add_le_add ht hzero
      _ ≤ geomCapacity r j * (r * u 0) + u 0 := add_le_add hu le_rfl
      _ = _ := by ring

noncomputable def logCharge (x : ℕ) : ℝ := Real.log (1 + 1/(3*(x : ℝ)))

lemma logCharge_le (x : ℕ) (hx : 0 < x) : logCharge x ≤ 1/(3*(x : ℝ)) := by
  unfold logCharge
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/(3*(x : ℝ)) by positivity)
  linarith

/-- Affine rows with a separate accumulated log debit. -/
def ChargedRows : ℕ → List ℕ → ℕ → ℝ → Prop
  | x, [], z, L => x = z ∧ L = 0
  | x, a :: as, z, L => ∃ y : ℕ, ∃ T : ℝ,
      2^a*y = 3*x+1 ∧ ChargedRows y as z T ∧ L = logCharge x + T

lemma rows_charge (x z : ℕ) (w : List ℕ) (h : Rows x w z) :
    ∃ L : ℝ, ChargedRows x w z L := by
  induction w generalizing x with
  | nil => exact ⟨0,h,rfl⟩
  | cons a w ih =>
    obtain ⟨y,hy,hz⟩ := h
    obtain ⟨T,hT⟩ := ih y hz
    exact ⟨logCharge x+T,y,T,hy,hT,rfl⟩

lemma charged_chunk_mass (k e n z : ℕ) (L : ℝ) (hn : 0 < n)
    (h : ChargedRows n (chunkWord (k,e)) z L) :
    L < 1/(n : ℝ) := by
  induction k generalizing n L with
  | zero =>
    obtain ⟨y,T,hy,⟨hyz,hT⟩,hL⟩ := h
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hL,hT,add_zero]
    refine (logCharge_le n hn).trans_lt ?_
    exact one_div_lt_one_div_of_lt hp (by linarith)
  | succ k ih =>
    have hh : ChargedRows n (1 :: chunkWord (k,e)) z L := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨y,T,hy,ht,hL⟩ := hh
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

lemma charged_rows_telescope (x z : ℕ) (w : List ℕ) (L : ℝ)
    (hx : 0 < x) (h : ChargedRows x w z L) :
    L = (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 +
      Real.log z - Real.log x := by
  induction w generalizing x L with
  | nil =>
    obtain ⟨hxy,hL⟩ := h
    subst z
    simp [hL]
  | cons a w ih =>
    obtain ⟨y,T,hy,ht,hL⟩ := h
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


lemma chargedRows_append (x z : ℕ) (u v : List ℕ) (L : ℝ) :
    ChargedRows x (u ++ v) z L ↔ ∃ y A B,
      ChargedRows x u y A ∧ ChargedRows y v z B ∧ L = A+B := by
  induction u generalizing x L with
  | nil =>
    constructor
    · intro h
      exact ⟨x,0,L,⟨rfl,rfl⟩,h,by simp⟩
    · rintro ⟨y,A,B,⟨hxy,hA⟩,h,hL⟩
      subst y
      subst A
      simpa [show L = B by simpa using hL] using h
  | cons a u ih =>
    constructor
    · rintro ⟨s,T,hs,ht,hL⟩
      obtain ⟨y,A,B,hA,hB,hT⟩ := (ih s T).mp ht
      refine ⟨y,logCharge x+A,B,⟨s,A,hs,hA,rfl⟩,hB,?_⟩
      rw [hL,hT,add_assoc]
    · rintro ⟨y,C,B,⟨s,A,hs,hA,hC⟩,hB,hL⟩
      refine ⟨s,A+B,hs,(ih s (A+B)).mpr ⟨y,A,B,hA,hB,rfl⟩,?_⟩
      rw [hL,hC,add_assoc]

lemma log_gap_pos (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    0 < (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 := by
  have hh : (3 : ℝ)^w.length < (2 : ℝ)^w.sum := by exact_mod_cast hg
  have hm := Real.strictMonoOn_log (show (3 : ℝ)^w.length ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (2 : ℝ)^w.sum ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hh
  rw [Real.log_pow, Real.log_pow] at hm
  linarith

lemma charged_chunk_terminal_pos (k e n z : ℕ) (L : ℝ) (hn : 0 < n)
    (h : ChargedRows n (chunkWord (k,e)) z L) : 0 < z := by
  induction k generalizing L n with
  | zero =>
    obtain ⟨y,T,hy,⟨hyz,hT⟩,hL⟩ := h
    by_contra! hz
    have hz' : y = 0 := by omega
    simp [hz'] at hy
  | succ k ih =>
    have hh : ChargedRows n (1 :: chunkWord (k,e)) z L := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨y,T,hy,ht,hL⟩ := hh
    have hpos : 0 < y := by
      by_contra! hz
      have hz' : y = 0 := by omega
      simp [hz'] at hy
    exact ih y T hpos ht

lemma charged_chunk_list_mass (cs : List Chunk) (x z : ℕ) (L : ℝ)
    (hx : 0 < x) (h : ChargedRows x (cs.flatMap chunkWord) z L) :
    ∃ starts : List ℕ, starts.length = cs.length ∧
      (∀ n ∈ starts, 0 < n) ∧
      L ≤ (starts.map (fun n => (1 : ℝ)/(n : ℝ))).sum ∧
      (cs ≠ [] → L < (starts.map (fun n => (1 : ℝ)/(n : ℝ))).sum) := by
  induction cs generalizing x L with
  | nil =>
    have hz : L = 0 := h.2
    exact ⟨[],rfl,by simp,by simp [hz],by simp⟩
  | cons c cs ih =>
    obtain ⟨y,A,B,ha,hb,hL⟩ :=
      (chargedRows_append x z (chunkWord c) (cs.flatMap chunkWord) L).mp h
    have hy := charged_chunk_terminal_pos c.1 c.2 x y A hx ha
    obtain ⟨ns,hl,hp,hm,_⟩ := ih y B hy hb
    have hs : L < (1 : ℝ)/(x : ℝ)+(ns.map (fun n => (1 : ℝ)/(n : ℝ))).sum := by
      rw [hL]
      exact add_lt_add_of_lt_of_le (charged_chunk_mass c.1 c.2 x y A hx ha) hm
    refine ⟨x :: ns, by simp [hl], ?_, ?_, ?_⟩
    · intro n hn
      rcases List.mem_cons.mp hn with he | ht
      · simpa [he] using hx
      · exact hp n ht
    · simpa using hs.le
    · intro _
      simpa using hs

/-- Any first passage out of the lower side supplies a crossing edge. -/
lemma log_height_crossing (u : ℕ → ℝ) (r lo hi : ℝ) (i t : ℕ)
    (hr : 0 ≤ r) (hgap : lo < hi) (h₀ : u i ≤ lo) (h₁ : hi ≤ u (i+t))
    (hedge : ∀ j, u (j+1) ≤ r*u j)
    (hband : ∀ j, u j ≤ lo ∨ hi ≤ u j) :
    hi ≤ r*lo := by
  induction t with
  | zero => simp at h₁; linarith
  | succ t ih =>
    rcases hband (i+t) with hh | hh
    · exact h₁.trans ((hedge (i+t)).trans (mul_le_mul_of_nonneg_left hh hr))
    · exact ih hh


/-- Transfer the crossing argument to adjacent ranks in a sorted copy of a cyclic array. -/
lemma sorted_neighbor_bound (u v : ℕ → ℝ) (p j : ℕ) (r : ℝ)
    (hj : j+1 < p) (hr : 1 ≤ r) (hv : 0 ≤ v j) (hmono : Monotone v)
    (hper : ∀ i, u (i+p) = u i) (hedge : ∀ i, u (i+1) ≤ r*u i)
    (hrepr : ∀ i, ∃ k < p, u i = v k)
    (hsorted : ∀ k < p, ∃ i < p, v k = u i) :
    v (j+1) ≤ r*v j := by
  by_cases hh : v (j+1) ≤ v j
  · exact hh.trans (by nlinarith)
  obtain ⟨a,ha,heqa⟩ := hsorted j (by omega)
  obtain ⟨b,hb,heqb⟩ := hsorted (j+1) hj
  have hband (i : ℕ) : u i ≤ v j ∨ v (j+1) ≤ u i := by
    obtain ⟨k,hk,he⟩ := hrepr i
    rw [he]
    by_cases hk' : k ≤ j
    · exact Or.inl (hmono hk')
    · exact Or.inr (hmono (by omega))
  have hreach : ∃ t : ℕ, v (j+1) ≤ u (a+t) := by
    by_cases hab : a ≤ b
    · exact ⟨b-a, by rw [show a+(b-a)=b by omega, heqb]⟩
    · refine ⟨b+p-a, ?_⟩
      rw [show a+(b+p-a)=b+p by omega, hper, heqb]
  obtain ⟨t,ht⟩ := hreach
  exact log_height_crossing u r (v j) (v (j+1)) a t (by linarith)
    (lt_of_not_ge hh) (ge_of_eq heqa) ht hedge hband

/-- Zero-based form of the sorted coordinate bound: pMass ≤ (j+S_(count-j)) v_j. -/
lemma sorted_coordinate_capacity (v : ℕ → ℝ) (count j : ℕ) (r pMass : ℝ)
    (hj : j < count) (hr : 0 ≤ r) (hmono : Monotone v)
    (hedge : ∀ i, i+1 < count → v (i+1) ≤ r*v i)
    (hmass : pMass ≤ ∑ i ∈ Finset.range count, v i) :
    pMass ≤ ((j : ℝ) + geomCapacity r (count-j)) * v j := by
  have hpre : (∑ i ∈ Finset.range j, v i) ≤ (j : ℝ) * v j := by
    calc
      _ ≤ ∑ _i ∈ Finset.range j, v j := by
        apply Finset.sum_le_sum
        intro i hi
        exact hmono (Nat.le_of_lt (Finset.mem_range.mp hi))
      _ = _ := by simp
  have htail : (∑ i ∈ Finset.range (count-j), v (j+i)) ≤ geomCapacity r (count-j) * v j := by
    -- Direct induction keeps the final edge in range.
    have haux (k : ℕ) (l : ℕ) (hk : l+k ≤ count) :
        (∑ i ∈ Finset.range k, v (l+i)) ≤ geomCapacity r k * v l := by
      induction k generalizing l with
      | zero => simp [geomCapacity]
      | succ k ih =>
        rw [Finset.sum_range_succ', geomCapacity]
        by_cases hk0 : k = 0
        · subst k
          simp [geomCapacity]
        · have hsh := ih (l+1) (by omega)
          have hcross : v (l+1) ≤ r*v l := hedge l (by omega)
          have hh := mul_le_mul_of_nonneg_left hcross (geomCapacity_nonneg r hr k)
          have hsh' : (∑ i ∈ Finset.range k, v (l+(i+1))) ≤
              geomCapacity r k * v (l+1) := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsh
          simp only [Nat.add_zero]
          calc
            _ ≤ geomCapacity r k * v (l+1) + v l := add_le_add hsh' le_rfl
            _ ≤ geomCapacity r k * (r*v l) + v l := add_le_add hh le_rfl
            _ = _ := by ring
    exact haux (count-j) j (by omega)
  calc
    _ ≤ ∑ i ∈ Finset.range count, v i := hmass
    _ = (∑ i ∈ Finset.range j, v i) +
        (∑ i ∈ Finset.range (count-j), v (j+i)) := by
      conv_lhs => rw [show count=j+(count-j) by omega, Finset.sum_range_add]
    _ ≤ (j : ℝ)*v j + geomCapacity r (count-j)*v j := add_le_add hpre htail
    _ = _ := by ring

lemma chunk_even_length (e z : ℕ) (hz : 0 < z) (ho : Odd z) :
    (2^(e-1)*z).factorization 2 = e-1 := by
  rw [Nat.factorization_mul (by positivity) hz.ne', Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat, Nat.add_zero]

lemma canonical_cycle_log_mass (w : List ℕ) (hw : w ≠ [])
    (hp : ∀ a ∈ w, 0 < a) (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ starts : List ℕ, starts.length = (w.filter (fun a => 2 ≤ a)).length ∧
      (∀ n ∈ starts, 0 < n) ∧
      0 < (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 ∧
      (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 <
        (starts.map (fun n => (1 : ℝ)/(n : ℝ))).sum := by
  obtain ⟨d,c,cs,hchunks,he,hlen,hsum,hcount⟩ := circular_chunks w hp hg
  let v := w.rotate d
  have hv : v ≠ [] := by simpa [v] using hw
  have hvlen : v.length = w.length := List.length_rotate _ _
  have hvsum : v.sum = w.sum := (List.rotate_perm _ _).sum_eq
  have hvp : ∀ a ∈ v, 0 < a := by simpa only [v, List.mem_rotate] using hp
  have hvg : 3 ^ v.length < 2 ^ v.sum := by simpa only [hvlen,hvsum] using hg
  have hvd : (2 ^ v.sum - 3 ^ v.length) ∣ syracuseAffineConstant v := by
    simpa only [hvlen,hvsum] using word_rotation_dvd w hw hg hd d
  obtain ⟨L,hL⟩ := rows_charge (xAt v 0) (xAt v 0) v (rows_canonical_cycle v hv hvg hvd)
  have hx := (xAt_pos_odd v hv hvp hvg hvd 0).1
  have ht := charged_rows_telescope (xAt v 0) (xAt v 0) v L hx hL
  have hgapL : L = (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 := by
    rw [ht, hvlen, hvsum]
    ring
  have hrows : ChargedRows (xAt v 0) ((c :: cs).flatMap chunkWord) (xAt v 0) L := by
    rw [hchunks]
    exact hL
  obtain ⟨starts,hn,hpos,_,hm⟩ := charged_chunk_list_mass (c :: cs) _ _ L hx hrows
  refine ⟨starts,hn.trans hcount,hpos,log_gap_pos w hg,?_⟩
  rw [← hgapL]
  exact hm (by simp)

end CycleMinima


theorem cf_gap_log (a b c d H p : ℕ) (hdet : c * b = a * d + 1)
    (hab : 2 ^ a < 3 ^ b) (hcd : 3 ^ d < 2 ^ c) (hp : p < b + d)
    (hgap : 3 ^ p < 2 ^ H) :
    (c : ℝ) * Real.log 2 - d * Real.log 3 ≤
      H * Real.log 2 - p * Real.log 3 := by
  have hb_pos : 0 < b := by
    by_contra hb
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
    have hab' : 2 ^ a < 1 := by
      simp [hb0] at hab
    have hpow : 0 < 2 ^ a := pow_pos (by norm_num : 0 < (2 : ℕ)) a
    omega

  have habR : (2 : ℝ) ^ a < (3 : ℝ) ^ b := by
    exact_mod_cast hab
  have hcdR : (3 : ℝ) ^ d < (2 : ℝ) ^ c := by
    exact_mod_cast hcd
  have hgapR : (3 : ℝ) ^ p < (2 : ℝ) ^ H := by
    exact_mod_cast hgap

  have habLog : (a : ℝ) * Real.log 2 < (b : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (show 0 < (2 : ℝ) ^ a by positivity) habR
    simpa only [Real.log_pow] using h
  have hcdLog : (d : ℝ) * Real.log 3 < (c : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (show 0 < (3 : ℝ) ^ d by positivity) hcdR
    simpa only [Real.log_pow] using h
  have hgapLog : (p : ℝ) * Real.log 3 < (H : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (show 0 < (3 : ℝ) ^ p by positivity) hgapR
    simpa only [Real.log_pow] using h

  have hb_posR : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast hb_pos
  have hlog2 : 0 < Real.log 2 :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)

  have hleft :
      ((a : ℝ) * (p : ℝ)) * Real.log 2 ≤
        ((b : ℝ) * (p : ℝ)) * Real.log 3 := by
    calc
      ((a : ℝ) * (p : ℝ)) * Real.log 2 =
          ((a : ℝ) * Real.log 2) * (p : ℝ) := by ring
      _ ≤ ((b : ℝ) * Real.log 3) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right habLog.le (by positivity)
      _ = ((b : ℝ) * (p : ℝ)) * Real.log 3 := by ring
  have hright :
      ((b : ℝ) * (p : ℝ)) * Real.log 3 <
        ((H : ℝ) * (b : ℝ)) * Real.log 2 := by
    calc
      ((b : ℝ) * (p : ℝ)) * Real.log 3 =
          ((p : ℝ) * Real.log 3) * (b : ℝ) := by ring
      _ < ((H : ℝ) * Real.log 2) * (b : ℝ) :=
        mul_lt_mul_of_pos_right hgapLog hb_posR
      _ = ((H : ℝ) * (b : ℝ)) * Real.log 2 := by ring
  have hapR : (a : ℝ) * (p : ℝ) < (H : ℝ) * (b : ℝ) := by
    exact lt_of_mul_lt_mul_right (hleft.trans_lt hright) hlog2.le
  have hap : a * p < H * b := by
    exact_mod_cast hapR

  let alpha : ℤ := (H : ℤ) * (b : ℤ) - (a : ℤ) * (p : ℤ)
  let beta : ℤ := (c : ℤ) * (p : ℤ) - (d : ℤ) * (H : ℤ)

  have hapZ : (a : ℤ) * (p : ℤ) < (H : ℤ) * (b : ℤ) := by
    exact_mod_cast hap
  have halpha_pos : 0 < alpha := by
    dsimp [alpha]
    exact sub_pos.mpr hapZ
  have halpha : (1 : ℤ) ≤ alpha := by
    omega

  have hdetZ :
      (c : ℤ) * (b : ℤ) = (a : ℤ) * (d : ℤ) + 1 := by
    exact_mod_cast hdet
  have hunit :
      (c : ℤ) * (b : ℤ) - (a : ℤ) * (d : ℤ) = 1 := by
    linarith

  have hp_decomp :
      (p : ℤ) = beta * (b : ℤ) + alpha * (d : ℤ) := by
    dsimp [alpha, beta]
    calc
      (p : ℤ) = (p : ℤ) * 1 := by ring
      _ = (p : ℤ) *
          ((c : ℤ) * (b : ℤ) - (a : ℤ) * (d : ℤ)) := by
        rw [hunit]
      _ = ((c : ℤ) * (p : ℤ) - (d : ℤ) * (H : ℤ)) * (b : ℤ) +
          ((H : ℤ) * (b : ℤ) - (a : ℤ) * (p : ℤ)) * (d : ℤ) := by
        ring
  have hH_decomp :
      (H : ℤ) = beta * (a : ℤ) + alpha * (c : ℤ) := by
    dsimp [alpha, beta]
    calc
      (H : ℤ) = (H : ℤ) * 1 := by ring
      _ = (H : ℤ) *
          ((c : ℤ) * (b : ℤ) - (a : ℤ) * (d : ℤ)) := by
        rw [hunit]
      _ = ((c : ℤ) * (p : ℤ) - (d : ℤ) * (H : ℤ)) * (a : ℤ) +
          ((H : ℤ) * (b : ℤ) - (a : ℤ) * (p : ℤ)) * (c : ℤ) := by
        ring

  have hbeta : beta ≤ 0 := by
    by_contra hbeta_not
    have hbeta_pos : 0 < beta := lt_of_not_ge hbeta_not
    have hbeta_one : (1 : ℤ) ≤ beta := by
      omega
    have hbeta_b : (b : ℤ) ≤ beta * (b : ℤ) := by
      have h := mul_le_mul_of_nonneg_right hbeta_one
        (show (0 : ℤ) ≤ (b : ℤ) by positivity)
      simpa using h
    have halpha_d : (d : ℤ) ≤ alpha * (d : ℤ) := by
      have h := mul_le_mul_of_nonneg_right halpha
        (show (0 : ℤ) ≤ (d : ℤ) by positivity)
      simpa using h
    have hsum :
        (b : ℤ) + (d : ℤ) ≤ beta * (b : ℤ) + alpha * (d : ℤ) :=
      add_le_add hbeta_b halpha_d
    have hpZ : (p : ℤ) < (b : ℤ) + (d : ℤ) := by
      exact_mod_cast hp
    rw [← hp_decomp] at hsum
    omega

  have hp_decompR :
      (p : ℝ) = (beta : ℝ) * (b : ℝ) + (alpha : ℝ) * (d : ℝ) := by
    exact_mod_cast hp_decomp
  have hH_decompR :
      (H : ℝ) = (beta : ℝ) * (a : ℝ) + (alpha : ℝ) * (c : ℝ) := by
    exact_mod_cast hH_decomp
  have halphaR : (1 : ℝ) ≤ (alpha : ℝ) := by
    exact_mod_cast halpha
  have hbetaR : (beta : ℝ) ≤ 0 := by
    exact_mod_cast hbeta

  have hsmall_neg :
      (a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3 < 0 :=
    sub_neg.mpr habLog
  have hlarge_pos :
      0 < (c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3 :=
    sub_pos.mpr hcdLog
  have hform :
      (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 =
        (alpha : ℝ) *
            ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) +
          (beta : ℝ) *
            ((a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3) := by
    rw [hH_decompR, hp_decompR]
    ring
  have hfirst :
      (c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3 ≤
        (alpha : ℝ) *
          ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) := by
    calc
      (c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3 =
          1 * ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) := by ring
      _ ≤ (alpha : ℝ) *
          ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) :=
        mul_le_mul_of_nonneg_right halphaR hlarge_pos.le
  have hsecond :
      0 ≤ (beta : ℝ) *
        ((a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3) :=
    mul_nonneg_of_nonpos_of_nonpos hbetaR hsmall_neg.le

  calc
    (c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3 ≤
        (alpha : ℝ) *
          ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) := hfirst
    _ ≤ (alpha : ℝ) *
          ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) +
        (beta : ℝ) *
          ((a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3) :=
      le_add_of_nonneg_right hsecond
    _ = (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 := hform.symm

theorem cf_gap_logb (a b c d H p : ℕ) (hdet : c * b = a * d + 1)
    (hab : 2 ^ a < 3 ^ b) (hcd : 3 ^ d < 2 ^ c) (hp : p < b + d)
    (hgap : 3 ^ p < 2 ^ H) :
    (c : ℝ) - d * Real.logb 2 3 ≤ H - p * Real.logb 2 3 := by
  have h := cf_gap_log a b c d H p hdet hab hcd hp hgap
  have hlog2 : 0 < Real.log 2 :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hdiv :
      ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) / Real.log 2 ≤
        ((H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) / Real.log 2 :=
    (div_le_div_iff_of_pos_right hlog2).2 h
  calc
    (c : ℝ) - d * Real.logb 2 3 =
        ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) / Real.log 2 := by
      rw [Real.logb]
      field_simp [ne_of_gt hlog2]
    _ ≤ ((H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) / Real.log 2 := hdiv
    _ = (H : ℝ) - p * Real.logb 2 3 := by
      rw [Real.logb]
      field_simp [ne_of_gt hlog2]


namespace DyadicTailAux

-- Induct on the shifted exponent, keeping the division cleared.
theorem mul_bound (k : ℕ) :
    (107 + 75 * (25 + k + 1)) * 6810 ≤ (2 : ℕ) ^ (25 + k) := by
  induction k with
  | zero =>
      exact Nat.le_of_ble_eq_true rfl
  | succ k ih =>
      have h2 : (2 : ℕ) ^ (25 + (k + 1)) = 2 ^ (25 + k) * 2 := by
        rw [show 25 + (k + 1) = (25 + k) + 1 from rfl, pow_succ]
      rw [h2]
      linarith

theorem div_bound (j : ℕ) (hj : 25 ≤ j) :
    107 + 75 * (j + 1) ≤ (2 : ℕ) ^ j / 6810 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < (6810 : ℕ))).2
    (mul_bound k)

end DyadicTailAux

theorem dyadic_tail_nat (p : ℕ) (hp : 2 ^ 25 ≤ p) :
    32 * 2 ^ 100 * p ^ 75 < 2 ^ (p / 6810) := by
  have hp0 : 0 < p :=
    lt_of_lt_of_le (by norm_num : 0 < (2 : ℕ) ^ 25) hp
  let j : ℕ := Nat.log 2 p
  have hj : 25 ≤ j :=
    Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) hp
  have hlo : (2 : ℕ) ^ j ≤ p :=
    Nat.pow_log_le_self 2 (ne_of_gt hp0)
  have hhi : p < (2 : ℕ) ^ (j + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) p
  have hq : 107 + 75 * (j + 1) ≤ p / 6810 :=
    (DyadicTailAux.div_bound j hj).trans (Nat.div_le_div_right hlo)
  have hpow : p ^ 75 < ((2 : ℕ) ^ (j + 1)) ^ 75 :=
    Nat.pow_lt_pow_left hhi (by norm_num : (75 : ℕ) ≠ 0)
  have hfactor : (2 : ℕ) ^ 107 = 128 * 2 ^ 100 := by
    norm_num
  calc
    32 * 2 ^ 100 * p ^ 75
        < 32 * 2 ^ 100 * ((2 : ℕ) ^ (j + 1)) ^ 75 :=
          Nat.mul_lt_mul_of_pos_left hpow (by positivity)
    _ ≤ 128 * 2 ^ 100 * ((2 : ℕ) ^ (j + 1)) ^ 75 :=
          Nat.mul_le_mul_right _ (by
            norm_num : (32 : ℕ) * 2 ^ 100 ≤ 128 * 2 ^ 100)
    _ = 2 ^ (107 + 75 * (j + 1)) := by
          rw [Nat.mul_comm 75 (j + 1),
            Nat.pow_add 2 107 ((j + 1) * 75),
            Nat.pow_mul 2 (j + 1) 75, hfactor]
    _ ≤ 2 ^ (p / 6810) :=
          Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hq

theorem dyadic_tail_real (p : ℕ) (hp : 2 ^ 25 ≤ p) (L : ℝ)
    (hL : L ≤ 32 / (2 : ℝ) ^ (p / 6810)) :
    L < 1 / (2 ^ 100 * (p : ℝ) ^ 75) := by
  have hp0 : 0 < p :=
    lt_of_lt_of_le (by norm_num : 0 < (2 : ℕ) ^ 25) hp
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hcross :
      (32 : ℝ) * 2 ^ 100 * (p : ℝ) ^ 75 <
        (2 : ℝ) ^ (p / 6810) := by
    exact_mod_cast (dyadic_tail_nat p hp)
  have hden1 : 0 < (2 : ℝ) ^ (p / 6810) := by positivity
  have hden2 : 0 < (2 : ℝ) ^ 100 * (p : ℝ) ^ 75 := by positivity
  apply lt_of_le_of_lt hL
  apply (div_lt_div_iff₀ hden1 hden2).2
  simpa only [mul_assoc, one_mul] using hcross

/- Append this file verbatim after MCYCLE-Core-r63fixed.lean (one import Mathlib).
   Verified with Lean 4.28.0 and Mathlib v4.28.0 using focused imports. -/

namespace CycleMinima

/-- The original charged rows with the actual source baseline at every row. -/
def BaselineRows (B : ℕ) : ℕ → List ℕ → ℕ → ℝ → Prop
  | x, [], z, L => x = z ∧ L = 0
  | x, a :: as, z, L => B ≤ x ∧ ∃ y : ℕ, ∃ T : ℝ,
      2^a*y = 3*x+1 ∧ BaselineRows B y as z T ∧ L = logCharge x + T

lemma baselineRows_forget (B x z : ℕ) (w : List ℕ) (L : ℝ)
    (h : BaselineRows B x w z L) : ChargedRows x w z L ∧ Rows x w z := by
  induction w generalizing x L with
  | nil => exact ⟨h,h.1⟩
  | cons a w ih =>
    obtain ⟨_,y,T,hy,ht,hL⟩ := h
    obtain ⟨hcharge,hrows⟩ := ih y T ht
    exact ⟨⟨y,T,hy,hcharge,hL⟩,⟨y,hy,hrows⟩⟩

lemma baselineRows_indexed (B : ℕ) (xs : ℕ → ℕ) (w : List ℕ) (t : ℕ)
    (hbase : ∀ j < w.length, B ≤ xs (t+j))
    (hrow : ∀ j (hj : j < w.length), 2 ^ w[j] * xs (t+j+1) = 3 * xs (t+j) + 1) :
    ∃ L : ℝ, BaselineRows B (xs t) w (xs (t+w.length)) L := by
  induction w generalizing t with
  | nil => exact ⟨0,by simp [BaselineRows]⟩
  | cons a w ih =>
    have hb : B ≤ xs t := by simpa using hbase 0 (by simp)
    have h0 := hrow 0 (by simp)
    change 2^a * xs (t+1) = 3*xs t+1 at h0

    have hbase' : ∀ j < w.length, B ≤ xs ((t+1)+j) := by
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

lemma baselineRows_append (B x z : ℕ) (u v : List ℕ) (L : ℝ) :
    BaselineRows B x (u ++ v) z L ↔ ∃ y A C,
      BaselineRows B x u y A ∧ BaselineRows B y v z C ∧ L = A+C := by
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

/-- Consecutive transitions of run starts, including an explicit terminal state. -/
def HeightChain : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs =>
      logHeight y ≤ growthRatio * logHeight x ∧ HeightChain (y :: xs)

lemma heightChain_indexed (xs : List ℕ) (h : HeightChain xs)
    (i : ℕ) (hi : i+1 < xs.length) :
    logHeight (xs.getD (i+1) 0) ≤ growthRatio * logHeight (xs.getD i 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      rcases i with _ | i
      · simpa only [List.getD_cons_zero,List.getD_cons_succ] using h.1
      · simpa only [List.getD_cons_succ] using ih h.2 i (by simpa using hi)

lemma baselineRun_partition (B : ℕ) (hB : 0 < B) (cs : List Chunk)
    (x z : ℕ) (L : ℝ) (hx : B ≤ x)
    (he : ∀ c ∈ cs, 2 ≤ c.2)
    (hz : B ≤ z) (h : BaselineRows B x (cs.flatMap chunkWord) z L) :
    ∃ ns : List ℕ, ns.length = cs.length ∧ (ns ++ [z]).head! = x ∧
      (∀ n ∈ ns, B ≤ n) ∧
      (↑((cs.map (fun c => (c.1+1 : ℕ))).sum) : ℝ) ≤ (ns.map logHeight).sum ∧
      HeightChain (ns ++ [z]) ∧
      L ≤ (ns.map (fun n : ℕ => (1 : ℝ)/(n : ℝ))).sum ∧
      (cs ≠ [] → L < (ns.map (fun n : ℕ => (1 : ℝ)/(n : ℝ))).sum) := by
  induction cs generalizing x L with
  | nil =>
    obtain ⟨h,zL⟩ := h
    exact ⟨[],rfl,by simpa using h.symm,by simp,by simp,by trivial,by simp [zL],by simp⟩
  | cons c cs ih =>
    obtain ⟨y,A,C,ha,hc,hL⟩ :=
      (baselineRows_append B x z (chunkWord c) (cs.flatMap chunkWord) L).mp h
    have hy : B ≤ y := by
      cases cs with
      | nil =>
        have hxy : y = z := hc.1
        simpa [hxy] using hz
      | cons d ds =>
        have hc' : BaselineRows B y (chunkWord d ++ ds.flatMap chunkWord) z C := hc
        rcases d with ⟨k,e⟩
        cases k <;>
          simp only [chunkWord,List.replicate_zero,List.replicate_succ,List.nil_append,List.cons_append] at hc' <;>
          exact hc'.1
    obtain ⟨ns,hlen,hhead,hbase,hcap,hchain,hC,_⟩ :=
      ih y C hy (fun d hd => he d (by simp [hd])) hc
    have hrows := baselineRows_forget B x y (chunkWord c) A ha
    have hcap' := chunk_capacity c.1 c.2 x y (he c (by simp)) hrows.2
    have hg := chunk_growth c.1 c.2 x y (he c (by simp)) hrows.2
    have hmass : L < (1 : ℝ)/(x : ℝ)+(ns.map (fun n : ℕ => (1 : ℝ)/(n : ℝ))).sum := by
      rw [hL]
      exact add_lt_add_of_lt_of_le
        (charged_chunk_mass c.1 c.2 x y A (hB.trans_le hx) hrows.1) hC
    refine ⟨x :: ns,by simp [hlen],by simp,?_,?_,?_,?_,?_⟩
    · intro n hn
      rcases List.mem_cons.mp hn with hn | hn
      · simpa [hn] using hx
      · exact hbase n hn
    · simpa only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one] using add_le_add hcap' hcap
    · cases ns with
      | nil =>
        simp only [List.nil_append,List.head!_cons] at hhead
        simpa [HeightChain,hhead] using hg
      | cons n ns =>
        simp only [List.cons_append,List.head!_cons] at hhead
        simpa [HeightChain,hhead] using And.intro hg hchain
    · simpa using hmass.le
    · intro _
      simpa using hmass


lemma getD_append_prefix (ns ms : List ℕ) (i : ℕ) (hi : i < ns.length) :
    (ns ++ ms).getD i 0 = ns.getD i 0 := by
  induction ns generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa only [List.cons_append,List.getD_cons_succ] using ih i (by simpa using hi)

lemma getD_append_last (ns : List ℕ) (z : ℕ) :
    (ns ++ [z]).getD ns.length 0 = z := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simpa only [List.cons_append,List.length_cons,List.getD_cons_succ] using ih

lemma getD_head (ns : List ℕ) (h : 0 < ns.length) :
    ns.getD 0 0 = ns.head! := by
  cases ns with
  | nil => simp at h
  | cons n ns => rfl

lemma heightChain_wrap (ns : List ℕ) (x : ℕ) (hp : 0 < ns.length)
    (hx : (ns ++ [x]).head! = x) (hc : HeightChain (ns ++ [x])) :
    ∀ i < ns.length,
      logHeight (ns.getD ((i+1)%ns.length) 0) ≤ growthRatio * logHeight (ns.getD i 0) := by
  intro i hi
  have hh := heightChain_indexed (ns ++ [x]) hc i (by simpa using hi)
  rw [getD_append_prefix ns [x] i hi] at hh
  by_cases hs : i+1 < ns.length

  · rw [Nat.mod_eq_of_lt hs]
    simpa only [getD_append_prefix ns [x] (i+1) hs] using hh
  · have he : i+1 = ns.length := by omega
    have hx' : ns.getD 0 0 = x := by
      rw [← getD_append_prefix ns [x] 0 hp, getD_head _ (by simp), hx]
    rw [he, Nat.mod_self, hx']
    simpa only [he, getD_append_last] using hh

lemma xAt_baseline_all (w : List ℕ) (B : ℕ) (hw : w ≠ [])
    (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (hb : ∀ j < w.length,
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate j)) :
    ∀ j, B ≤ xAt w j := by
  intro j
  have hp : 0 < w.length := List.length_pos_iff.mpr hw
  have hdiv := word_rotation_dvd w hw hg hd (j % w.length)
  have hf := Nat.mul_div_cancel' hdiv
  change (2 ^ w.sum - 3 ^ w.length) * xAt w (j % w.length) =
    syracuseAffineConstant (w.rotate (j % w.length)) at hf
  have hineq := hb (j % w.length) (Nat.mod_lt j hp)
  rw [← hf, mul_comm B] at hineq
  have hD : 0 < (2 ^ w.sum - 3 ^ w.length) := Nat.sub_pos_of_lt hg
  have hq : B ≤ xAt w (j % w.length) := by
    by_contra! hn
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hn hD)) hineq
  simpa only [xAt,List.rotate_mod] using hq

theorem canonical_run_bridge (w : List ℕ) (B : ℕ) (hw : w ≠ []) (hB : 0 < B)
    (hp : ∀ a ∈ w, 0 < a) (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (hb : ∀ j < w.length,
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate j)) :
    ∃ ns : List ℕ, 0 < ns.length ∧ ns.length = (w.filter (fun a => 2 ≤ a)).length ∧
      (∀ n ∈ ns, B ≤ n) ∧ (w.length : ℝ) ≤ (ns.map logHeight).sum ∧
      (∀ i < ns.length,
        logHeight (ns.getD ((i+1)%ns.length) 0) ≤ growthRatio * logHeight (ns.getD i 0)) ∧
      (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 <
        (ns.map (fun n : ℕ => (1 : ℝ)/(n : ℝ))).sum := by
  obtain ⟨d,c,cs,hchunks,he,hlen,_,hcount⟩ := circular_chunks w hp hg
  let v := w.rotate d
  have hv : v ≠ [] := by simpa [v] using hw
  have hvlen : v.length = w.length := List.length_rotate _ _
  have hvsum : v.sum = w.sum := (List.rotate_perm _ _).sum_eq
  have hvg : 3 ^ v.length < 2 ^ v.sum := by simpa only [hvlen,hvsum] using hg
  have hvd : (2 ^ v.sum - 3 ^ v.length) ∣ syracuseAffineConstant v := by
    simpa only [hvlen,hvsum] using word_rotation_dvd w hw hg hd d
  have hvbase (j : ℕ) : B ≤ xAt v j := by
    simpa only [v,xAt,List.rotate_rotate,hvlen,hvsum,
      List.length_rotate,(List.rotate_perm w d).sum_eq] using
      xAt_baseline_all w B hw hg hd hb (d+j)
  have hperiod (j : ℕ) : xAt v (j % v.length) = xAt v j := by
    simp only [xAt,List.rotate_mod]
  obtain ⟨L,hL⟩ := baselineRows_indexed B (xAt v) v 0 (fun j _ => by simpa only [Nat.zero_add] using hvbase j)
    (fun j hj => by
      have hh := xAt_row v hv hvg hvd j hj
      simpa only [List.getD_eq_getElem v 0 hj,hperiod,Nat.zero_add] using hh)
  have hcycle : BaselineRows B (xAt v 0) v (xAt v 0) L := by
    simpa [xAt,List.rotate_length] using hL
  have ht := charged_rows_telescope (xAt v 0) (xAt v 0) v L
    (hB.trans_le (hvbase 0)) (baselineRows_forget B _ _ _ _ hcycle).1
  have hgapL : L = (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 := by
    rw [ht,hvlen,hvsum]
    ring
  have hc : BaselineRows B (xAt v 0) ((c :: cs).flatMap chunkWord) (xAt v 0) L := by
    rw [hchunks]
    exact hcycle
  obtain ⟨ns,hn,hhead,hnbase,hcap,hchain,_,hmass⟩ :=
    baselineRun_partition B hB (c :: cs) _ _ L (hvbase 0) he (hvbase 0) hc
  have hnp : 0 < ns.length := by simp [hn]
  refine ⟨ns,hnp,hn.trans hcount,hnbase,?_,heightChain_wrap ns _ hnp hhead hchain,?_⟩
  · rwa [hlen] at hcap
  · rw [← hgapL]
    exact hmass (by simp)

end CycleMinima

namespace CycleMinima
open scoped BigOperators

lemma sum_map_getD_range {A : Type} [AddCommMonoid A] (ns : List ℕ) (f : ℕ → A) :
    (ns.map f).sum = ∑ i ∈ Finset.range ns.length, f (ns.getD i 0) := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.map_cons,List.sum_cons,List.getD_cons_zero,List.getD_cons_succ,ih,add_comm]

lemma getD_mem_of_lt (ns : List ℕ) (i : ℕ) (hi : i < ns.length) :
    ns.getD i 0 ∈ ns := by
  rw [List.getD_eq_getElem ns 0 hi]
  exact List.getElem_mem hi

lemma mem_has_getD (ns : List ℕ) (n : ℕ) (hn : n ∈ ns) :
    ∃ i < ns.length, ns.getD i 0 = n := by
  obtain ⟨i,hi,h⟩ := List.getElem_of_mem hn
  exact ⟨i,hi,(List.getD_eq_getElem ns 0 hi).trans h⟩

lemma sorted_getD_le (ns : List ℕ) (h : ns.Pairwise (· ≤ ·))
    (i j : ℕ) (hij : i ≤ j) (hj : j < ns.length) : ns.getD i 0 ≤ ns.getD j 0 := by
  induction ns generalizing i j with
  | nil => simp at hj
  | cons n ns ih =>
    obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp h
    rcases j with _ | j
    · have he : i = 0 := by omega
      simp [he]
    rcases i with _ | i
    · simpa [List.getD_cons_zero,List.getD_cons_succ] using
        hfirst _ (getD_mem_of_lt ns j (by simpa using hj))
    · simp only [List.getD_cons_succ]
      exact ih htail i j (by omega) (by simpa using hj)

lemma logHeight_mono : Monotone logHeight := by
  intro a b h
  unfold logHeight
  have ha : (0 : ℝ) < (a : ℝ)+1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ)+1 := by positivity
  have hab : (a : ℝ)+1 ≤ (b : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact div_le_div_of_nonneg_right
    (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) hab)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The ranked list is an actual permutation; its indexed coordinate envelope
therefore charges the same states as the canonical product. -/
theorem ranked_run_bridge (ns : List ℕ) (pMass : ℝ) (hn : 0 < ns.length)
    (hcap : pMass ≤ (ns.map logHeight).sum)
    (hedge : ∀ i < ns.length,
      logHeight (ns.getD ((i+1)%ns.length) 0) ≤ growthRatio * logHeight (ns.getD i 0)) :
    ∃ ss : List ℕ, List.Perm ss ns ∧ ss.Pairwise (· ≤ ·) ∧
      ∀ j < ss.length, pMass ≤ ((j : ℝ) + geomCapacity growthRatio (ss.length-j)) *
        logHeight (ss.getD j 0) := by
  let leN : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  let ss := ns.mergeSort leN
  have hp : List.Perm ss ns := List.mergeSort_perm ns leN
  have hbs : ss.Pairwise (fun a b => (leN a b : Prop)) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        have hab' : a ≤ b := by simpa [leN] using hab
        have hbc' : b ≤ c := by simpa [leN] using hbc
        simpa [leN] using hab'.trans hbc')
      (fun a b => by
        rcases le_total a b with h | h <;> simp [leN,h]) ns
  have hsorted : ss.Pairwise (· ≤ ·) := by simpa [leN] using hbs
  have hlen : ss.length = ns.length := hp.length_eq
  have hs : 0 < ss.length := by simpa [hlen] using hn
  let u (i : ℕ) := logHeight (ns.getD (i%ns.length) 0)
  let v (i : ℕ) := logHeight (ss.getD (min i (ss.length-1)) 0)
  have hvget {i : ℕ} (hi : i < ss.length) : v i = logHeight (ss.getD i 0) := by
    simp [v,min_eq_left (show i ≤ ss.length-1 by omega)]
  have huvget {i : ℕ} (hi : i < ns.length) : u i = logHeight (ns.getD i 0) := by
    simp [u,Nat.mod_eq_of_lt hi]
  have hmono : Monotone v := by
    intro i j hij
    apply logHeight_mono
    exact sorted_getD_le ss hsorted _ _
      (min_le_min_right _ hij) (by omega)
  have hpos : 1 ≤ growthRatio := by norm_num [growthRatio]
  have hnext (i : ℕ) : u (i+1) ≤ growthRatio * u i := by
    have h := hedge (i%ns.length) (Nat.mod_lt i hn)
    have hm : (i%ns.length+1)%ns.length = (i+1)%ns.length := by
      rw [Nat.add_mod (i%ns.length),Nat.mod_mod]
      exact (Nat.add_mod i 1 ns.length).symm
    simpa only [u,hm] using h
  have hrep (i : ℕ) : ∃ k < ss.length, u i = v k := by
    have hm := getD_mem_of_lt ns (i%ns.length) (Nat.mod_lt i hn)
    obtain ⟨k,hk,he⟩ := mem_has_getD ss _ (hp.mem_iff.mpr hm)
    exact ⟨k,hk,by simp only [hvget hk,he,u]⟩
  have hrep' (k : ℕ) (hk : k < ss.length) : ∃ i < ss.length, v k = u i := by
    have hm := getD_mem_of_lt ss k hk
    obtain ⟨i,hi,he⟩ := mem_has_getD ns _ (hp.mem_iff.mp hm)
    exact ⟨i,by simpa [hlen] using hi,by rw [hvget hk,huvget hi,he]⟩
  have hvstep (i : ℕ) (hi : i+1 < ss.length) : v (i+1) ≤ growthRatio * v i :=
    sorted_neighbor_bound u v ss.length i growthRatio hi hpos (logHeight_nonneg _)
      hmono (by intro j; simp [u,hlen]) hnext hrep hrep'
  have hsum : pMass ≤ ∑ i ∈ Finset.range ss.length, v i := by
    have hperm : (ss.map logHeight).sum = (ns.map logHeight).sum := (hp.map _).sum_eq
    rw [← hperm,sum_map_getD_range] at hcap
    convert hcap using 1
    apply Finset.sum_congr rfl
    intro i hi
    exact hvget (Finset.mem_range.mp hi)
  refine ⟨ss,hp,hsorted,?_⟩
  intro j hj
  simpa only [hvget hj] using
    sorted_coordinate_capacity v ss.length j growthRatio pMass hj (by linarith) hmono hvstep hsum

lemma geomCapacity_mono_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    Monotone (geomCapacity r) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact geomCapacity_nonneg r hr 1
  | succ i ih => exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hr)

lemma recip_logHeight_gt (n R : ℕ) (hn : 0 < n) (h : (R : ℝ) < logHeight n) :
    (1 : ℝ)/(n : ℝ) ≤ 1/(2:ℝ)^R := by
  have hlog := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h
  have hp : (2:ℝ)^R < (n:ℝ)+1 := by
    by_contra! hf
    have hm := Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr (show (0:ℝ) < (n:ℝ)+1 by positivity))
      (Set.mem_Ioi.mpr (show (0:ℝ) < (2:ℝ)^R by positivity)) hf
    rw [Real.log_pow] at hm
    exact (not_le_of_gt hlog) hm
  have hf : (2:ℕ)^R < n+1 := by exact_mod_cast hp
  have hf' : (2:ℝ)^R ≤ (n:ℝ) := by exact_mod_cast (show (2:ℕ)^R ≤ n by omega)
  exact one_div_le_one_div_of_le (by positivity) hf'


lemma rank_mass_split (ss : List ℕ) (k : ℕ) (hk : k ≤ ss.length) (A C : ℝ)
    (hA : ∀ i < k, (1:ℝ)/(ss.getD i 0 : ℝ) ≤ A)
    (hC : ∀ i < ss.length, k ≤ i → (1:ℝ)/(ss.getD i 0 : ℝ) ≤ C) :
    (ss.map (fun n : ℕ => (1:ℝ)/(n : ℝ))).sum ≤ (k:ℝ)*A + ((ss.length-k:ℕ):ℝ)*C := by
  rw [sum_map_getD_range]
  calc
    _ = (∑ i ∈ Finset.range k, (1:ℝ)/(ss.getD i 0 : ℝ)) +
        (∑ i ∈ Finset.range (ss.length-k), (1:ℝ)/(ss.getD (k+i) 0 : ℝ)) := by
      conv_lhs => rw [show ss.length=k+(ss.length-k) by omega,Finset.sum_range_add]
    _ ≤ _ := by
      apply add_le_add
      · calc
          _ ≤ ∑ _i ∈ Finset.range k, A :=
            Finset.sum_le_sum (fun i hi => hA i (Finset.mem_range.mp hi))
          _ = _ := by simp
      · calc
          _ ≤ ∑ _i ∈ Finset.range (ss.length-k), C := by
            apply Finset.sum_le_sum
            intro i hi
            have h := Finset.mem_range.mp hi
            exact hC (k+i) (by omega) (by omega)
          _ = _ := by simp

theorem canonical_child18_bounds (w : List ℕ) (hw : w ≠ [])
    (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (hbaseline : ∀ j < w.length,
      (2310000:ℕ) * (2^w.sum - 3^w.length) ≤ syracuseAffineConstant (w.rotate j))
    (hfew : (w.filter (fun a => 2 ≤ a)).length ≤ 18) :
    ∃ ns : List ℕ, ns.length ≤ 18 ∧ (∀ n ∈ ns, 2310000 ≤ n) ∧
      ((w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 <
          (ns.map (fun n : ℕ => (1:ℝ)/(n:ℝ))).sum) ∧
      (31867 ≤ w.length → (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 <
          10/(2:ℝ)^27 + 8/2310000) ∧
      (190537 ≤ w.length → (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 <
          1/(2:ℝ)^27 + 17/(2:ℝ)^42) ∧
      (190537 ≤ w.length → ∀ n ∈ ns, (w.length : ℝ)/6810 < logHeight n) := by
  obtain ⟨ns,hnp,hnlen,hnbase,hcap,hcyc,hmass⟩ :=
    canonical_run_bridge w 2310000 hw (by decide) hpositive hgap hdiv hbaseline
  obtain ⟨ss,hperm,hsorted,hrank⟩ := ranked_run_bridge ns (w.length : ℝ) hnp hcap hcyc
  have hspos : 0 < ss.length := by rw [hperm.length_eq]; exact hnp
  have hslen : ss.length ≤ 18 := by rw [hperm.length_eq,hnlen]; exact hfew
  have hbase (n : ℕ) (hn : n ∈ ss) : 2310000 ≤ n := hnbase n (hperm.mem_iff.mp hn)
  have hrat (i : ℕ) (hi : i < ss.length) : (1:ℝ)/(ss.getD i 0 : ℝ) ≤ 1/2310000 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hbase _ (getD_mem_of_lt ss i hi))
  have hfull : (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 <
      (ss.map (fun n : ℕ => (1:ℝ)/(n:ℝ))).sum := by
    rw [(hperm.map _).sum_eq]
    exact hmass
  have hg0 : 0 ≤ growthRatio := by norm_num [growthRatio]
  have hgm := geomCapacity_mono_of_nonneg growthRatio hg0
  have h18 : geomCapacity growthRatio 18 < 6810 := by norm_num [geomCapacity,growthRatio]
  have h8 : (27:ℝ)*(8+geomCapacity growthRatio 10) < 31867 := by
    norm_num [geomCapacity,growthRatio]
  have h1 : (42:ℝ)*(1+geomCapacity growthRatio 17) < 190537 := by
    norm_num [geomCapacity,growthRatio]
  have hrank0 := hrank 0 hspos
  simp only [Nat.cast_zero,zero_add,Nat.sub_zero] at hrank0
  have hall (hp : 190537 ≤ w.length) {i : ℕ} (hi : i < ss.length) :
      (w.length : ℝ)/6810 < logHeight (ss.getD i 0) := by
    have hnonneg := logHeight_nonneg (ss.getD 0 0)
    have hlt := (hgm hslen).trans_lt h18
    have hz : 0 < logHeight (ss.getD 0 0) := by
      have hp' : (0:ℝ) < (w.length:ℝ) := by exact_mod_cast (show 0 < w.length by omega)
      by_contra! hh
      have he : logHeight (ss.getD 0 0) = 0 := le_antisymm hh hnonneg
      rw [he,mul_zero] at hrank0
      linarith
    have hl := hrank0.trans_lt (mul_lt_mul_of_pos_right hlt hz)
    exact ((div_lt_iff₀ (by norm_num : (0:ℝ)<6810)).2 (by simpa [mul_comm] using hl)).trans_le
      (logHeight_mono (sorted_getD_le ss hsorted 0 i (by omega) hi))
  have hhigh (hp : 190537 ≤ w.length) {i : ℕ} (hi : i < ss.length) :
      27 < logHeight (ss.getD i 0) := by
    have hh : (190537:ℝ) ≤ (w.length:ℝ) := by exact_mod_cast hp
    have hlt : (27:ℝ) < (w.length : ℝ)/6810 :=
      (lt_div_iff₀ (by norm_num : (0:ℝ)<6810)).2 (by linarith)
    exact hlt.trans (hall hp hi)
  have h27 (hp : 31867 ≤ w.length) (i : ℕ) (hi : i < ss.length) (hi' : 8 ≤ i) :
      27 < logHeight (ss.getD i 0) := by
    have h8i : 8 < ss.length := by omega
    have hcalc := hrank 8 h8i
    have hsum : (8:ℝ) + geomCapacity growthRatio (ss.length-8) ≤
        8 + geomCapacity growthRatio 10 := add_le_add le_rfl (hgm (by omega))
    have hmon := logHeight_mono (sorted_getD_le ss hsorted 8 i hi' hi)
    by_contra! hh
    have hv := hmon.trans hh
    have hbound := mul_le_mul hsum hv (logHeight_nonneg _) (by
      have := geomCapacity_nonneg growthRatio hg0 10
      linarith)
    have hp' : (31867:ℝ) ≤ (w.length:ℝ) := by exact_mod_cast hp
    exact (not_le_of_gt h8) (by simpa [mul_comm] using hp'.trans (hcalc.trans hbound))
  have h42 (hp : 190537 ≤ w.length) (i : ℕ) (hi : i < ss.length) (hi' : 1 ≤ i) :
      42 < logHeight (ss.getD i 0) := by
    have h1i : 1 < ss.length := by omega
    have hcalc := hrank 1 h1i
    simp only [Nat.cast_one] at hcalc
    have hsum : (1:ℝ) + geomCapacity growthRatio (ss.length-1) ≤
        1 + geomCapacity growthRatio 17 := add_le_add le_rfl (hgm (by omega))
    have hmon := logHeight_mono (sorted_getD_le ss hsorted 1 i hi' hi)
    by_contra! hh
    have hv := hmon.trans hh
    have hbound := mul_le_mul hsum hv (logHeight_nonneg _) (by
      have := geomCapacity_nonneg growthRatio hg0 17
      linarith)
    have hp' : (190537:ℝ) ≤ (w.length:ℝ) := by exact_mod_cast hp
    exact (not_le_of_gt h1) (by simpa [mul_comm] using hp'.trans (hcalc.trans hbound))
  refine ⟨ss,hslen,hbase,hfull,?_,?_,?_⟩
  · intro hp
    by_cases hk : 8 ≤ ss.length
    · have hm := rank_mass_split ss 8 hk (1/2310000) (1/(2:ℝ)^27)
        (fun i hi => hrat i (by omega))
        (fun i hi hki => recip_logHeight_gt _ 27 (by
          have := hbase _ (getD_mem_of_lt ss i hi)
          omega) (h27 hp i hi hki))
      have hcnt : (↑(ss.length-8) : ℝ) ≤ 10 := by exact_mod_cast (show ss.length-8≤10 by omega)
      have hh := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ 1/(2:ℝ)^27)
      exact hfull.trans_le (hm.trans (by linarith))
    · have hm := rank_mass_split ss ss.length le_rfl (1/2310000) (1/(2:ℝ)^27)
        hrat (fun i hi hki => by omega)
      have hh : (ss.length : ℝ) ≤ 8 := by exact_mod_cast (show ss.length≤8 by omega)
      have hh' := mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 1/2310000)
      have hpos : 0 ≤ 10/(2:ℝ)^27 := by positivity
      exact hfull.trans_le (hm.trans (by simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]; linarith))
  · intro hp
    have hrec (i : ℕ) (hi : i < ss.length) : 0 < ss.getD i 0 := by
      have := hbase _ (getD_mem_of_lt ss i hi)
      omega
    have hm := rank_mass_split ss 1 (by omega) (1/(2:ℝ)^27) (1/(2:ℝ)^42)
      (fun i hi => recip_logHeight_gt _ 27 (hrec i (by omega)) (hhigh hp (by omega)))
      (fun i hi hki => recip_logHeight_gt _ 42 (hrec i hi) (h42 hp i hi hki))
    have hcnt : (↑(ss.length-1) : ℝ) ≤ 17 := by exact_mod_cast (show ss.length-1≤17 by omega)
    have hh := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ 1/(2:ℝ)^42)
    exact hfull.trans_le (hm.trans (by linarith))
  · intro hp n hn
    obtain ⟨i,hi,he⟩ := mem_has_getD ss n hn
    simpa only [he] using hall hp hi

end CycleMinima


namespace CycleMinima

open scoped BigOperators

/-- The two Taylor sums use Mathlib's proved real-log remainder, not a numeric oracle. -/
lemma child18_log2_bounds :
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

lemma child18_log3_bounds :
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

noncomputable def child18Gap (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Sign-level unimodular version of the checked preamble's cf_gap_log.
The extra second conclusion takes the lower convergent's error when p<d. -/
lemma child18_cf_both (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : child18Gap a b < 0) (hd : 0 < child18Gap c d)
    (hp : p < b + d) (hpos : 0 < child18Gap H p) :
    child18Gap c d ≤ child18Gap H p ∧
      (p < d → -child18Gap a b ≤ child18Gap H p) := by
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
      (b : ℝ) * child18Gap H p + (p : ℝ) * (-child18Gap a b) := by
    rw [hAR]
    unfold child18Gap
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
  have hform : child18Gap H p =
      (A : ℝ) * child18Gap c d + (B : ℝ) * child18Gap a b := by
    unfold child18Gap
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : child18Gap c d ≤ (A : ℝ) * child18Gap c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  constructor
  · rw [hform]
    linarith only [hfirst, hBterm]
  · intro hpd
    have hBneg : B < 0 := by
      by_contra hn
      have hBn := mul_nonneg (le_of_not_gt hn) (show (0 : ℤ) ≤ b by positivity)
      have hq : (d : ℤ) ≤ B * b + A * d := by omega
      rw [← hj] at hq
      have hpr : (p : ℤ) < d := by exact_mod_cast hpd
      exact (not_lt_of_ge hq) hpr
    have hBminus : B ≤ (-1 : ℤ) := by omega
    have hBminusR : (B : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hBminus
    have hsecond : -child18Gap a b ≤ (B : ℝ) * child18Gap a b := by
      simpa only [neg_one_mul] using mul_le_mul_of_nonpos_right hBminusR ha.le
    rw [hform]
    linarith only [hsecond, hfirst, hd]

lemma child18_gap1 (H p : ℕ) (hp : p < 31867) (h : 0 < child18Gap H p) :
    (18 / 1000000 : ℝ) < child18Gap H p := by
  obtain ⟨hl2, hu2⟩ := child18_log2_bounds
  obtain ⟨hl3, hu3⟩ := child18_log3_bounds
  have hf : (18 / 1000000 : ℝ) < child18Gap 24727 15601 := by
    norm_num [child18Gap]
    linarith only [hl2, hu3]
  have hb : child18Gap 50508 31867 < 0 := by
    norm_num [child18Gap]
    linarith only [hu2, hl3]
  exact hf.trans_le
    (child18_cf_both 50508 31867 24727 15601 H p
      (by norm_num) (by norm_num) hb (by linarith only [hf]) (by omega) h).1

lemma child18_gap2 (H p : ℕ) (hp : p < 190537) (h : 0 < child18Gap H p) :
    (359 / 100000000 : ℝ) < child18Gap H p := by
  obtain ⟨hl2, hu2⟩ := child18_log2_bounds
  obtain ⟨hl3, hu3⟩ := child18_log3_bounds
  have hf : (359 / 100000000 : ℝ) < -child18Gap 176251 111202 := by
    norm_num [child18Gap]
    linarith only [hu2, hl3]
  have hd : 0 < child18Gap 301994 190537 := by
    norm_num [child18Gap]
    linarith only [hl2, hu3]
  exact hf.trans_le
    ((child18_cf_both 176251 111202 301994 190537 H p (by norm_num) (by norm_num)
      (by linarith only [hf]) hd (by omega) h).2 hp)

lemma child18_gap3 (H p : ℕ) (hp : p < 10590737) (h : 0 < child18Gap H p) :
    (1 / 100000000 : ℝ) < child18Gap H p := by
  obtain ⟨hl2, hu2⟩ := child18_log2_bounds
  obtain ⟨hl3, hu3⟩ := child18_log3_bounds
  have hf : (1 / 100000000 : ℝ) < child18Gap 301994 190537 := by
    norm_num [child18Gap]
    linarith only [hl2, hu3]
  have ha : child18Gap 16785921 10590737 < 0 := by
    norm_num [child18Gap]
    linarith only [hu2, hl3]
  exact hf.trans_le
    (child18_cf_both 16785921 10590737 301994 190537 H p (by norm_num) (by norm_num)
      ha (by linarith only [hf]) (by omega) h).1

lemma child18_gap4 (H p : ℕ) (hp : p < 53715833) (h : 0 < child18Gap H p) :
    (1 / 1000000000 : ℝ) < child18Gap H p := by
  obtain ⟨hl2, hu2⟩ := child18_log2_bounds
  obtain ⟨hl3, hu3⟩ := child18_log3_bounds
  have hf : (1 / 1000000000 : ℝ) < child18Gap 17087915 10781274 := by
    norm_num [child18Gap]
    linarith only [hl2, hu3]
  have ha : child18Gap 85137581 53715833 < 0 := by
    norm_num [child18Gap]
    linarith only [hu2, hl3]
  exact hf.trans_le
    (child18_cf_both 85137581 53715833 17087915 10781274 H p (by norm_num) (by norm_num)
      ha (by linarith only [hf]) (by omega) h).1

end CycleMinima

namespace CycleMinima

lemma child18_nat_of_height {n R : ℕ} (h : (R : ℝ) < logHeight n) :
    (2 : ℕ)^R ≤ n := by
  by_contra hn
  have hnat : n + 1 ≤ (2 : ℕ)^R := by omega
  have hr : (n : ℝ) + 1 ≤ (2 : ℝ)^R := by exact_mod_cast hnat
  have hlog := Real.log_le_log (show 0 < (n : ℝ) + 1 by positivity) hr
  rw [Real.log_pow] at hlog
  unfold logHeight at h
  have hs := (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).1 h
  exact (not_lt_of_ge hlog) hs

lemma child18_recip_sum (ns : List ℕ) (b : ℕ) (hb : 0 < b)
    (hn : ∀ n ∈ ns, b ≤ n) :
    (ns.map (fun n : ℕ => (1 : ℝ)/(n : ℝ))).sum ≤ (ns.length : ℝ)/(b : ℝ) := by
  induction ns with
  | nil => simp
  | cons n t ih =>
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have hbn : (b : ℝ) ≤ n := by exact_mod_cast hn n (by simp)
      have hs : (1 : ℝ)/(n : ℝ) ≤ 1/(b : ℝ) := one_div_le_one_div_of_le hbR hbn
      have ht := ih (fun x hx => hn x (by simp [hx]))
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_div]
      linarith [hs, ht]

/-- Numerical bootstrap and final arithmetic, parameterized only by the
actual run-charge and capacity estimates delivered by the run bridge. -/
lemma child18_close (H p : ℕ) (hH : 0 < H) (hp : 0 < p)
    (hpos : 0 < child18Gap H p)
    (hsep : ∀ u v : ℕ, 0 < u → 0 < v →
      (1:ℝ)/(2^100*(v:ℝ)^75) < |(u:ℝ)*Real.log 2-(v:ℝ)*Real.log 3|)
    (ns : List ℕ) (hsize : ns.length ≤ 18)
    (hbase : ∀ n ∈ ns, 2310000 ≤ n)
    (hcharge : child18Gap H p < (ns.map (fun n : ℕ => (1:ℝ)/(n:ℝ))).sum)
    (hf2 : 31867 ≤ p → child18Gap H p < 10/(2:ℝ)^27+8/2310000)
    (hf3 : 190537 ≤ p → child18Gap H p < 1/(2:ℝ)^27+17/(2:ℝ)^42)
    (hh : 190537 ≤ p → ∀ n ∈ ns, (p:ℝ)/6810 < logHeight n) : False := by
  have hsizeR : (ns.length : ℝ) ≤ 18 := by exact_mod_cast hsize
  have hp1 : 31867 ≤ p := by
    by_contra h
    have hx := child18_gap1 H p (by omega) hpos
    have hs := child18_recip_sum ns 2310000 (by decide) hbase
    have hs' := hcharge.trans_le hs
    linarith only [hx, hs', hsizeR]
  have hp2 : 190537 ≤ p := by
    by_contra h
    have hx := child18_gap2 H p (by omega) hpos
    have hs := hf2 hp1
    norm_num at hs hx
    linarith only [hs, hx]
  have hp3 : 10590737 ≤ p := by
    by_contra h
    have hx := child18_gap3 H p (by omega) hpos
    have hs := hf3 hp2
    norm_num at hs hx
    linarith only [hs, hx]
  have hp3R : (10590737 : ℝ) ≤ p := by exact_mod_cast hp3
  have hb35 : ∀ n ∈ ns, (2 : ℕ)^35 ≤ n := fun n hn =>
    child18_nat_of_height (R := 35) (by
      norm_num
      linarith only [hh hp2 n hn, hp3R])
  have hp4 : 53715833 ≤ p := by
    by_contra h
    have hx := child18_gap4 H p (by omega) hpos
    have hs := child18_recip_sum ns ((2 : ℕ)^35) (by positivity) hb35
    have hs' := hcharge.trans_le hs
    norm_num at hs' hx
    linarith only [hsizeR, hs', hx]
  let q := p / 6810
  have hq : q * 6810 ≤ p := Nat.div_mul_le_self _ _
  have hqr : (q : ℝ) * 6810 ≤ p := by exact_mod_cast hq
  have hqle : (q : ℝ) ≤ (p : ℝ)/6810 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 6810)).2 hqr
  have hbound : ∀ n ∈ ns, (2 : ℕ)^q ≤ n :=
    fun n hn => child18_nat_of_height (hqle.trans_lt (hh hp2 n hn))
  have hs := child18_recip_sum ns ((2 : ℕ)^q) (by positivity) hbound
  push_cast at hs
  have hpow : (2 : ℕ)^25 ≤ p := by
    have hm : (2 : ℕ)^25 ≤ 53715833 := by norm_num
    exact hm.trans hp4
  have hL : child18Gap H p ≤ 32/(2:ℝ)^(p/6810) := by
    have hhL : child18Gap H p ≤ (ns.length:ℝ)/(2:ℝ)^q :=
      hcharge.le.trans hs
    exact hhL.trans (div_le_div_of_nonneg_right (hsizeR.trans (by norm_num))
      (by positivity))
  have hcmp := dyadic_tail_real p hpow (child18Gap H p) hL
  have hsep' := hsep H p hH hp
  change _ < |child18Gap H p| at hsep'
  rw [abs_of_pos hpos] at hsep'
  exact (not_lt_of_ge hcmp.le) hsep'

end CycleMinima

open CycleMinima in
theorem syracuse_primitive_word_affine_nondivisibility_with_rotated_baseline_few_minima
    (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hFew : (w.filter (fun a => 2 ≤ a)).length ≤ 18)
    (hsep : ∀ u v : ℕ, 0 < u → 0 < v →
      (1:ℝ) / (2^100 * (v:ℝ)^75) < |(u:ℝ) * Real.log 2 - (v:ℝ) * Real.log 3|) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  intro hdiv
  have hp : 0 < w.length := by omega
  have hw : w ≠ [] := by
    intro he
    simp [he] at hp
  have hH : 0 < w.sum := by
    by_contra hn
    have hz : w.sum = 0 := by omega
    rw [hz, pow_zero] at hgap
    have hP : 0 < (3 : ℕ)^w.length := by positivity
    omega
  obtain ⟨ns, hsize, hbase, hcharge, hf2, hf3, hh⟩ :=
    canonical_child18_bounds w hw hpositive hgap hdiv hrotatedBaseline hFew
  have hpos : 0 < child18Gap w.sum w.length := log_gap_pos w hgap
  exact (fun (_ : _) (_ : _) (_ : _) (_ : _) =>
    child18_close w.sum w.length hH hp hpos hsep ns hsize hbase hcharge hf2 hf3 hh)
    hprimitive hlow hlowSharp hbaselineBudget

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hFew : (w.filter (fun a => 2 ≤ a)).length ≤ 18) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w :=
  syracuse_primitive_word_affine_nondivisibility_with_rotated_baseline_few_minima w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline hFew
    (fun u v hu hv => CollatzPade.log_two_log_three_separation u v hu hv)
