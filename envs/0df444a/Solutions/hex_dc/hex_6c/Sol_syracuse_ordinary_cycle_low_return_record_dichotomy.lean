-- Prove2me | solution 1 for syracuse_ordinary_cycle_low_return_record_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T20:44:16.561638+00:00
-- url     : https://prove2.me/submissions/e2906e74-54f3-4431-b5a4-6a043e11a1e5

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

namespace Brox

/-- Exact realization of a positive accelerated `3x+k` word. -/
def RealizesArc (k : ℕ) : ℕ → List ℕ → ℕ → Prop
  | x, [], y => y = x
  | x, e :: es, y =>
      ∃ z : ℕ,
        Odd z ∧
        2 ^ e * z = 3 * x + k ∧
        RealizesArc k z es y

/-- Composition of the row equations gives the published affine identity. -/
theorem realizesArc_affine {k x y : ℕ} {w : List ℕ}
    (h : RealizesArc k x w y) :
    2 ^ w.sum * y =
      3 ^ w.length * x + k * syracuseAffineConstant w := by
  induction w generalizing x with
  | nil =>
      simpa [RealizesArc, syracuseAffineConstant] using h
  | cons e es ih =>
      simp only [RealizesArc] at h
      rcases h with ⟨z, hz, hstep, htail⟩
      have hs := ih htail
      calc
        2 ^ (e :: es).sum * y =
            2 ^ e * (2 ^ es.sum * y) := by
          simp [pow_add, mul_assoc]
        _ = 2 ^ e *
            (3 ^ es.length * z +
              k * syracuseAffineConstant es) := by
          rw [hs]
        _ = 3 ^ es.length * (2 ^ e * z) +
            k * (2 ^ e * syracuseAffineConstant es) := by
          ring
        _ = 3 ^ es.length * (3 * x + k) +
            k * (2 ^ e * syracuseAffineConstant es) := by
          rw [hstep]
        _ = 3 ^ (e :: es).length * x +
            k * syracuseAffineConstant (e :: es) := by
          simp [syracuseAffineConstant, pow_succ]
          ring

end Brox

namespace CycleAux

lemma word_constant_append (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
      simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
      rw [ih, pow_add, pow_add]
      ring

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

/-- The cycle state at which `w.rotate i` is read. -/
def cycX (w : List ℕ) (i : ℕ) : ℕ :=
  syracuseAffineConstant (w.rotate i) / (2 ^ w.sum - 3 ^ w.length)

/-- The letter applied at step `m` (cyclic). -/
def cycLetter (w : List ℕ) (m : ℕ) : ℕ := w.getD (m % w.length) 0

lemma cycX_mul (w : List ℕ) (i : ℕ)
    (hcycle : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i)) :
    (2 ^ w.sum - 3 ^ w.length) * cycX w i = syracuseAffineConstant (w.rotate i) :=
  Nat.mul_div_cancel' hcycle

lemma cycX_mod (w : List ℕ) (m : ℕ) : cycX w (m % w.length) = cycX w m := by
  unfold cycX
  rw [List.rotate_mod]

lemma cycLetter_mod (w : List ℕ) (m : ℕ) : cycLetter w (m % w.length) = cycLetter w m := by
  unfold cycLetter
  rw [Nat.mod_mod]

lemma cycLetter_pos (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a) (m : ℕ) :
    1 ≤ cycLetter w m := by
  unfold cycLetter
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have hlt : m % w.length < w.length := Nat.mod_lt _ hlen
  rw [List.getD_eq_getElem _ _ hlt]
  exact hpos _ (List.getElem_mem hlt)

lemma cycX_odd (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (i : ℕ) : Odd (cycX w i) := by
  have hrne : w.rotate i ≠ [] := by simpa using hw
  have hrpos : ∀ a ∈ w.rotate i, 0 < a := fun a ha => hpos a ((List.mem_rotate).mp ha)
  have h1 := word_constant_odd (w.rotate i) hrne hrpos
  rw [← cycX_mul w i (hcycle i)] at h1
  exact Nat.Odd.of_mul_right h1

lemma cycX_floor (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (hbase : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (i : ℕ) : 2310000 ≤ cycX w i := by
  have h := hbase i
  rw [← cycX_mul w i (hcycle i)] at h
  have hD : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hgap
  nlinarith

lemma cycX_step (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (i : ℕ) : 2 ^ cycLetter w i * cycX w (i + 1) = 3 * cycX w i + 1 := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have hrne : w.rotate i ≠ [] := by simpa using hw
  obtain ⟨a, tl, hrot⟩ : ∃ a tl, w.rotate i = a :: tl := by
    cases h : w.rotate i with
    | nil => exact absurd h hrne
    | cons a tl => exact ⟨a, tl, rfl⟩
  have hlt : i % w.length < w.length := Nat.mod_lt _ hlen
  have ha : a = cycLetter w i := by
    have h0 := List.getElem_rotate w i 0 (by simpa using hlen)
    simp only [hrot] at h0
    unfold cycLetter
    rw [List.getD_eq_getElem _ _ hlt]
    simpa using h0
  have hsum : (a :: tl).sum = w.sum := by
    rw [← hrot]; exact (List.rotate_perm w i).sum_eq
  have hlenr : (a :: tl).length = w.length := by
    rw [← hrot]; exact List.length_rotate w i
  have hgap' : 3 ^ (a :: tl).length < 2 ^ (a :: tl).sum := by
    rw [hsum, hlenr]; exact hgap
  have hrow := word_rotation_row a tl hgap'
  rw [← hrot, List.rotate_rotate] at hrow
  rw [(List.rotate_perm w i).sum_eq, List.length_rotate] at hrow
  have h1 := cycX_mul w i (hcycle i)
  have h2 := cycX_mul w (i + 1) (hcycle (i + 1))
  rw [← ha]
  have hD : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hgap
  have e : (2 ^ w.sum - 3 ^ w.length) * (2 ^ a * cycX w (i + 1)) =
      (2 ^ w.sum - 3 ^ w.length) * (3 * cycX w i + 1) := by
    calc (2 ^ w.sum - 3 ^ w.length) * (2 ^ a * cycX w (i + 1))
        = 2 ^ a * ((2 ^ w.sum - 3 ^ w.length) * cycX w (i + 1)) := by ring
      _ = 2 ^ a * syracuseAffineConstant (w.rotate (i + 1)) := by rw [h2]
      _ = 3 * syracuseAffineConstant (w.rotate i) + (2 ^ w.sum - 3 ^ w.length) := by
          exact hrow
      _ = 3 * ((2 ^ w.sum - 3 ^ w.length) * cycX w i) + (2 ^ w.sum - 3 ^ w.length) := by rw [h1]
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left hD e

end CycleAux

namespace CycleAux

/-- Bundle of the hypotheses on a cycle word. -/
structure CycHyp (w : List ℕ) : Prop where
  ne : w ≠ []
  pos : ∀ a ∈ w, 0 < a
  gap : 3 ^ w.length < 2 ^ w.sum
  cyc : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i)
  base : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i)

lemma arc_snoc (k x z y a : ℕ) (u : List ℕ) (hu : Brox.RealizesArc k x u z) (hy : Odd y)
    (hstep : 2 ^ a * y = 3 * z + k) : Brox.RealizesArc k x (u ++ [a]) y := by
  induction u generalizing x with
  | nil =>
    simp only [Brox.RealizesArc] at hu
    subst hu
    exact ⟨y, hy, hstep, rfl⟩
  | cons e es ih =>
    obtain ⟨z1, hz1, hs1, hr1⟩ := hu
    exact ⟨z1, hz1, hs1, ih z1 hr1⟩

lemma arc_cyc (w : List ℕ) (H : CycHyp w) (i : ℕ) :
    ∀ d : ℕ, Brox.RealizesArc 1 (cycX w i) ((List.range d).map (fun t => cycLetter w (i + t)))
      (cycX w (i + d)) := by
  intro d
  induction d with
  | zero => simp [Brox.RealizesArc]
  | succ d ih =>
    rw [List.range_succ, List.map_append]
    apply arc_snoc 1 _ (cycX w (i + d)) _ _ _ ih (cycX_odd w H.ne H.pos H.cyc (i + (d + 1)))
    have hstep := cycX_step w H.ne H.gap H.cyc (i + d)
    rw [Nat.add_assoc] at hstep
    simpa using hstep

lemma list_sum_range (g : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map g).sum = ∑ t ∈ Finset.range d, g t := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma list_count_range (g : ℕ → ℕ) (d : ℕ) :
    (((List.range d).map g).filter (fun a => 2 ≤ a)).length =
      ∑ t ∈ Finset.range d, (if 2 ≤ g t then 1 else 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      Finset.sum_range_succ]
    by_cases h : 2 ≤ g d <;> simp [h]

end CycleAux

namespace CycleAux

lemma sum_getD (l : List ℕ) : l.sum = ∑ t ∈ Finset.range l.length, l.getD t 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    ring

lemma count_getD (l : List ℕ) :
    (l.filter (fun a => 2 ≤ a)).length =
      ∑ t ∈ Finset.range l.length, (if 2 ≤ l.getD t 0 then 1 else 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    by_cases h : 2 ≤ a <;> simp [h, add_comm]

lemma cycX_ge_min (w : List ℕ) (hw : w ≠ []) (i0 : ℕ)
    (hmin : ∀ t, t < w.length → cycX w i0 ≤ cycX w t) (t : ℕ) : cycX w i0 ≤ cycX w t := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  rw [← cycX_mod w t]
  exact hmin _ (Nat.mod_lt _ hlen)

lemma exists_low (w : List ℕ) (H : CycHyp w)
    (hpade : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) :
    ∃ i0 : ℕ, i0 < w.length ∧ 2 ≤ cycLetter w (i0 + w.length - 1) ∧
      cycX w i0 ≤ 2 ^ 100 * w.length ^ 76 := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr H.ne
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hlen⟩
  obtain ⟨i0, hi0mem, hi0min⟩ := Finset.exists_min_image (Finset.range w.length) (cycX w) hne
  have hi0 : i0 < w.length := Finset.mem_range.mp hi0mem
  have hmin : ∀ t, cycX w i0 ≤ cycX w t :=
    cycX_ge_min w H.ne i0 (fun t ht => hi0min t (Finset.mem_range.mpr ht))
  have hper : cycX w (i0 + w.length) = cycX w i0 := by
    rw [← cycX_mod w (i0 + w.length), Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
  have hfloor := cycX_floor w H.gap H.cyc H.base
  have hM : (0 : ℝ) < cycX w i0 := by
    have := hfloor i0
    exact_mod_cast (by omega : 0 < cycX w i0)
  refine ⟨i0, hi0, ?_, ?_⟩
  · -- run entry
    have hstep := cycX_step w H.ne H.gap H.cyc (i0 + w.length - 1)
    have e1 : i0 + w.length - 1 + 1 = i0 + w.length := by omega
    rw [e1, hper] at hstep
    have hge := hmin (i0 + w.length - 1)
    have hpos := cycLetter_pos w H.ne H.pos (i0 + w.length - 1)
    by_contra hlt
    have h1 : cycLetter w (i0 + w.length - 1) = 1 := by omega
    rw [h1] at hstep
    have := hfloor i0
    omega
  · -- lowness from the Pade input
    have hp : (0 : ℝ) < w.length := by exact_mod_cast hlen
    have hlog : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 =
        ∑ t ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (cycX w t : ℝ))) := by
      have hx : ∀ t, (0 : ℝ) < cycX w t := by
        intro t
        have := hfloor t
        exact_mod_cast (by omega : 0 < cycX w t)
      have hrow : ∀ t, (cycLetter w t : ℝ) * Real.log 2 + Real.log (cycX w (t + 1)) =
          Real.log 3 + Real.log (cycX w t) + Real.log (1 + 1 / (3 * (cycX w t : ℝ))) := by
        intro t
        have h := cycX_step w H.ne H.gap H.cyc t
        have hR : (2 : ℝ) ^ cycLetter w t * cycX w (t + 1) = 3 * cycX w t + 1 := by
          exact_mod_cast h
        have h1 : Real.log ((2 : ℝ) ^ cycLetter w t * cycX w (t + 1)) =
            (cycLetter w t : ℝ) * Real.log 2 + Real.log (cycX w (t + 1)) := by
          rw [Real.log_mul (by positivity) (hx _).ne', Real.log_pow]
        have h2 : (3 : ℝ) * cycX w t + 1 = 3 * cycX w t * (1 + 1 / (3 * (cycX w t : ℝ))) := by
          field_simp [(hx t).ne']
        have h3 : Real.log (3 * (cycX w t : ℝ) * (1 + 1 / (3 * (cycX w t : ℝ)))) =
            Real.log 3 + Real.log (cycX w t) + Real.log (1 + 1 / (3 * (cycX w t : ℝ))) := by
          rw [Real.log_mul (mul_pos (by norm_num) (hx t)).ne' (by have := hx t; positivity),
            Real.log_mul (by norm_num) (hx _).ne']
        rw [← h1, hR, h2, h3]
      have hs := Finset.sum_congr rfl (fun t (_ : t ∈ Finset.range w.length) => hrow t)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      have hshift : ∑ t ∈ Finset.range w.length, Real.log (cycX w (t + 1)) =
          ∑ t ∈ Finset.range w.length, Real.log (cycX w t) := by
        have h1 := Finset.sum_range_succ' (fun t => Real.log (cycX w t)) w.length
        have h2 := Finset.sum_range_succ (fun t => Real.log (cycX w t)) w.length
        have h3 : cycX w w.length = cycX w 0 := by
          have := cycX_mod w w.length
          rw [Nat.mod_self] at this
          exact this.symm
        rw [h3] at h2
        linarith
      have hsumletter : ∑ t ∈ Finset.range w.length, (cycLetter w t : ℝ) = (w.sum : ℝ) := by
        rw [sum_getD w]
        push_cast
        apply Finset.sum_congr rfl
        intro t ht
        unfold cycLetter
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
      rw [← Finset.sum_mul, hsumletter] at hs
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      linarith
    have hbound : ∑ t ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (cycX w t : ℝ))) ≤
        (w.length : ℝ) * (1 / (3 * (cycX w i0 : ℝ))) := by
      calc ∑ t ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (cycX w t : ℝ)))
          ≤ ∑ t ∈ Finset.range w.length, (1 / (3 * (cycX w i0 : ℝ))) := by
            apply Finset.sum_le_sum
            intro t _
            have hxt : (0 : ℝ) < cycX w t := by
              have := hfloor t
              exact_mod_cast (by omega : 0 < cycX w t)
            have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (cycX w t : ℝ)) by positivity)
            have h2 : 1 / (3 * (cycX w t : ℝ)) ≤ 1 / (3 * (cycX w i0 : ℝ)) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (cycX w i0 : ℝ) ≤ cycX w t := by exact_mod_cast hmin t
              linarith
            linarith
        _ = (w.length : ℝ) * (1 / (3 * (cycX w i0 : ℝ))) := by simp
    have hpade' : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
        (w.length : ℝ) * (1 / (3 * (cycX w i0 : ℝ))) :=
      lt_of_lt_of_le hpade (hlog.le.trans hbound)
    -- 1/(2^100 p^75) < p * (1/(3 M))
    have hlt : 3 * (cycX w i0 : ℝ) < 2 ^ 100 * (w.length : ℝ) ^ 76 := by
      have h1 : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) < (w.length : ℝ) / (3 * cycX w i0) := by
        rwa [mul_one_div] at hpade'
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      have e : (2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76 = 2 ^ 100 * (w.length : ℝ) ^ 75 * w.length := by ring
      rw [e]
      nlinarith
    have : (cycX w i0 : ℝ) ≤ 2 ^ 100 * (w.length : ℝ) ^ 76 := by linarith
    exact_mod_cast this

end CycleAux

namespace CycleAux

lemma sum_shift (f : ℕ → ℕ) (p : ℕ) (hf : ∀ m, f (m + p) = f m) :
    ∀ a : ℕ, ∑ t ∈ Finset.range p, f (a + t) = ∑ t ∈ Finset.range p, f t := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Finset.sum_range_succ' (fun t => f (a + t)) p
    have h2 := Finset.sum_range_succ (fun t => f (a + t)) p
    have h3 : f (a + p) = f (a + 0) := by rw [hf]; rfl
    have h4 : ∑ t ∈ Finset.range p, f (a + (t + 1)) = ∑ t ∈ Finset.range p, f (a + t) := by
      try simp only at h1 h2
      omega
    rw [← ih, ← h4]
    apply Finset.sum_congr rfl
    intro t _
    rw [show a + 1 + t = a + (t + 1) by ring]

end CycleAux

namespace CycleAux

lemma cycLetter_congr (w : List ℕ) (x y : ℕ) (h : x % w.length = y % w.length) :
    cycLetter w x = cycLetter w y := by
  unfold cycLetter; rw [h]

lemma letter_mod_shift (w : List ℕ) (hw : w ≠ []) (m : ℕ) :
    cycLetter w (m % w.length + w.length - 1) = cycLetter w (m + w.length - 1) := by
  apply cycLetter_congr
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have h := Nat.mod_add_div m w.length
  have e : m + w.length - 1 = (m % w.length + w.length - 1) + w.length * (m / w.length) := by
    omega
  rw [e, Nat.add_mul_mod_self_left]

end CycleAux

namespace LRPAux

lemma runWord_constant (m b : ℕ) :
    syracuseAffineConstant (List.replicate m 1 ++ [b + 1]) + 2 ^ (m + 1) = 3 ^ (m + 1) := by
  induction m with
  | zero => norm_num [syracuseAffineConstant]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [syracuseAffineConstant, List.length_append, List.length_replicate,
      List.length_singleton, pow_one]
    rw [pow_succ 2 (m + 1), pow_succ 3 (m + 1)]
    omega

/-- One run `1^m (b+1)` from `X` to `Y`: the factored identity. -/
lemma run_factor {m b X Y : ℕ}
    (hrun : 2 ^ (List.replicate m 1 ++ [b + 1]).sum * Y =
      3 ^ (List.replicate m 1 ++ [b + 1]).length * X +
        syracuseAffineConstant (List.replicate m 1 ++ [b + 1])) :
    2 ^ (m + 1) * (2 ^ b * Y + 1) = 3 ^ (m + 1) * (X + 1) := by
  have hsum : (List.replicate m 1 ++ [b + 1]).sum = m + b + 1 := by
    simp [Nat.add_assoc]
  have hlength : (List.replicate m 1 ++ [b + 1]).length = m + 1 := by simp
  rw [hsum, hlength] at hrun
  have hoffset := runWord_constant m b
  have hsplit : 2 ^ (m + b + 1) = 2 ^ (m + 1) * 2 ^ b := by
    rw [show m + b + 1 = (m + 1) + b by omega, pow_add]
  calc 2 ^ (m + 1) * (2 ^ b * Y + 1) = 2 ^ (m + b + 1) * Y + 2 ^ (m + 1) := by
        rw [hsplit]; ring
    _ = (3 ^ (m + 1) * X + syracuseAffineConstant (List.replicate m 1 ++ [b + 1])) +
          2 ^ (m + 1) := by rw [hrun]
    _ = 3 ^ (m + 1) * X + 3 ^ (m + 1) := by omega
    _ = 3 ^ (m + 1) * (X + 1) := by ring

/-- The rows of a run are at most `log₂ (X + 1)`, and the next entry grows by at most
`(3/2)^(m+1)`: `log₂ (Y + 1) ≤ δ log₂ (X + 1)`. -/
lemma run_step {m b X Y : ℕ}
    (hrun : 2 ^ (List.replicate m 1 ++ [b + 1]).sum * Y =
      3 ^ (List.replicate m 1 ++ [b + 1]).length * X +
        syracuseAffineConstant (List.replicate m 1 ++ [b + 1])) :
    ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((X : ℝ) + 1) ∧
      Real.logb 2 ((Y : ℝ) + 1) ≤ Real.logb 2 3 * Real.logb 2 ((X : ℝ) + 1) := by
  have hf := run_factor hrun
  have hcop : Nat.Coprime (2 ^ (m + 1)) (3 ^ (m + 1)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    norm_num
  have hdvd : 2 ^ (m + 1) ∣ X + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨2 ^ b * Y + 1, hf.symm⟩
  have hpow : 2 ^ (m + 1) ≤ X + 1 := Nat.le_of_dvd (by omega) hdvd
  have hX1 : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  have hY1 : (0 : ℝ) < (Y : ℝ) + 1 := by positivity
  have hrows : ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((X : ℝ) + 1) := by
    have h2 : ((2 : ℝ) ^ (m + 1)) ≤ (X : ℝ) + 1 := by exact_mod_cast hpow
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    simpa using this
  refine ⟨hrows, ?_⟩
  -- 2^(m+1) (Y+1) ≤ 3^(m+1) (X+1)
  have hle : 2 ^ (m + 1) * (Y + 1) ≤ 3 ^ (m + 1) * (X + 1) := by
    rw [← hf]
    apply Nat.mul_le_mul_left
    have : Y ≤ 2 ^ b * Y := Nat.le_mul_of_pos_left Y (by positivity)
    omega
  have hleR : (2 : ℝ) ^ (m + 1) * ((Y : ℝ) + 1) ≤ 3 ^ (m + 1) * ((X : ℝ) + 1) := by
    exact_mod_cast hle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hleR
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  have h3 : ((m + 1 : ℕ) : ℝ) * (Real.logb 2 3 - 1) ≤
      Real.logb 2 ((X : ℝ) + 1) * (Real.logb 2 3 - 1) :=
    mul_le_mul_of_nonneg_right hrows (by linarith)
  nlinarith

end LRPAux

open LRPAux in
/-- Low-return record inequality for an arc of `r` runs.  The run entries `X 0, …, X r` are linked
by the run identities `2 ^ (sum u) * X (i+1) = 3 ^ |u| * X i + C u` for `u = (1^(m i), b i + 1)`.
If `X 0 ≤ B` and `S` is the number of fresh records `X q > X k` (all `k < q`) among `1 ≤ q < r`,
then the odd-row mass `N = ∑ (m i + 1)` satisfies `N ≤ log₂ (B + 1) * r * δ ^ S`, `δ = log₂ 3`. -/
theorem low_return_record_rows (X m b : ℕ → ℕ) (r B : ℕ)
    (hstart : X 0 ≤ B)
    (hrun : ∀ i < r,
      2 ^ (List.replicate (m i) 1 ++ [b i + 1]).sum * X (i + 1) =
        3 ^ (List.replicate (m i) 1 ++ [b i + 1]).length * X i +
          syracuseAffineConstant (List.replicate (m i) 1 ++ [b i + 1])) :
    ((∑ i ∈ Finset.range r, (m i + 1) : ℕ) : ℝ) ≤
      Real.logb 2 ((B : ℝ) + 1) * (r : ℝ) *
        (Real.logb 2 3) ^ ((Finset.Ico 1 r).filter (fun q => ∀ k < q, X k < X q)).card := by
  classical
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  set δ := Real.logb 2 3 with hδdef
  set U : ℕ → ℝ := fun i => Real.logb 2 ((X i : ℝ) + 1) with hU
  have hU0 : ∀ i, 0 ≤ U i := fun i => by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ X i := by positivity
    linarith
  have hstep : ∀ i < r, U (i + 1) ≤ δ * U i := fun i hi => (run_step (hrun i hi)).2
  have hrows : ∀ i < r, ((m i + 1 : ℕ) : ℝ) ≤ U i := fun i hi => (run_step (hrun i hi)).1
  set P : ℕ → Prop := fun q => ∀ k < q, X k < X q with hP
  set S : ℕ → ℕ := fun i => ((Finset.Icc 1 i).filter P).card with hS
  have hSsucc : ∀ i, S (i + 1) = S i + (if P (i + 1) then 1 else 0) := by
    intro i
    simp only [hS, Finset.card_filter]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hSmono : ∀ k i, k ≤ i → S k ≤ S i := by
    intro k i hki
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, le_trans hq.1.2 hki⟩, hq.2⟩
  -- record profile
  have hprof : ∀ i, i < r → U i ≤ U 0 * δ ^ (S i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp [hS]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj : j < r := by omega
        by_cases hrec : P (j + 1)
        · rw [hSsucc, if_pos hrec, pow_succ]
          have hih := ih j (by omega) hj
          calc U (j + 1) ≤ δ * U j := hstep j hj
            _ ≤ δ * (U 0 * δ ^ (S j)) := mul_le_mul_of_nonneg_left hih (by linarith)
            _ = U 0 * (δ ^ (S j) * δ) := by ring
            _ = _ := by ring
        · rw [hSsucc, if_neg hrec, add_zero]
          simp only [hP, not_forall, not_lt] at hrec
          obtain ⟨k, hk, hXk⟩ := hrec
          have hUk : U (j + 1) ≤ U k := by
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            have : (X (j + 1) : ℝ) ≤ X k := by exact_mod_cast hXk
            linarith
          have hihk := ih k (by omega) (by omega)
          calc U (j + 1) ≤ U k := hUk
            _ ≤ U 0 * δ ^ (S k) := hihk
            _ ≤ U 0 * δ ^ (S j) := by
              apply mul_le_mul_of_nonneg_left _ (hU0 0)
              exact pow_le_pow_right₀ hδ (hSmono k j (by omega))
  have hdepth : ∀ i, i < r → S i ≤ ((Finset.Ico 1 r).filter P).card := by
    intro i hi
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 hi⟩, hq.2⟩
  have hU0B : U 0 ≤ Real.logb 2 ((B : ℝ) + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (X 0 : ℝ) ≤ B := by exact_mod_cast hstart
    linarith
  have heach : ∀ i ∈ Finset.range r, ((m i + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((B : ℝ) + 1) * δ ^ ((Finset.Ico 1 r).filter P).card := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    calc ((m i + 1 : ℕ) : ℝ) ≤ U i := hrows i hir
      _ ≤ U 0 * δ ^ (S i) := hprof i hir
      _ ≤ U 0 * δ ^ ((Finset.Ico 1 r).filter P).card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ (hdepth i hir)) (hU0 0)
      _ ≤ _ := mul_le_mul_of_nonneg_right hU0B (by positivity)
  calc ((∑ i ∈ Finset.range r, (m i + 1) : ℕ) : ℝ)
      = ∑ i ∈ Finset.range r, ((m i + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ Finset.range r, Real.logb 2 ((B : ℝ) + 1) * δ ^ ((Finset.Ico 1 r).filter P).card :=
        Finset.sum_le_sum heach
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring


namespace ChainAux

open Classical

/-- next run entry after `e`, for a letter sequence `f` with infinitely many big letters. -/
noncomputable def nxt (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) (e : ℕ) : ℕ :=
  e + Nat.find (hinf e) + 1

noncomputable def seq (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) : ℕ → ℕ
  | 0 => 0
  | j + 1 => nxt f hinf (seq f hinf j)

lemma nxt_big (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) (e : ℕ) :
    2 ≤ f (nxt f hinf e - 1) := by
  have h := Nat.find_spec (hinf e)
  have : nxt f hinf e - 1 = e + Nat.find (hinf e) := by unfold nxt; omega
  rw [this]; exact h

lemma nxt_ones (f : ℕ → ℕ) (hone : ∀ t, 1 ≤ f t) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) (e v : ℕ)
    (hv : v < Nat.find (hinf e)) : f (e + v) = 1 := by
  have h := Nat.find_min (hinf e) hv
  have := hone (e + v)
  omega

lemma nxt_gt (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) (e : ℕ) : e < nxt f hinf e := by
  unfold nxt; omega

lemma seq_lt (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) (j : ℕ) :
    seq f hinf j < seq f hinf (j + 1) := by
  show seq f hinf j < nxt f hinf (seq f hinf j)
  exact nxt_gt f hinf _

lemma seq_strictMono (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) :
    StrictMono (seq f hinf) :=
  strictMono_nat_of_lt_succ (seq_lt f hinf)

lemma le_seq (f : ℕ → ℕ) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u)) (j : ℕ) : j ≤ seq f hinf j :=
  (seq_strictMono f hinf).id_le j

lemma seq_cover (f : ℕ → ℕ) (hone : ∀ t, 1 ≤ f t) (hinf : ∀ e, ∃ u, 2 ≤ f (e + u))
    (s : ℕ) (hs : s = 0 ∨ 2 ≤ f (s - 1)) : ∃ k, seq f hinf k = s := by
  rcases hs with rfl | hs
  · exact ⟨0, rfl⟩
  · by_cases hs0' : s = 0
    · exact ⟨0, hs0'.symm⟩
    have hs0 : 0 < s := by omega
    have hex : ∃ k, s - 1 < seq f hinf k := ⟨s, by have := le_seq f hinf s; omega⟩
    have hk0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      simp [seq] at this
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : s - 1 < seq f hinf (k + 1) := by
      have := Nat.find_spec hex; rwa [hk] at this
    have hge : ¬ (s - 1 < seq f hinf k) := by
      have := Nat.find_min hex (show k < Nat.find hex by omega); exact this
    refine ⟨k + 1, ?_⟩
    set e := seq f hinf k with he
    have hnx : seq f hinf (k + 1) = e + Nat.find (hinf e) + 1 := rfl
    rw [hnx] at hlt ⊢
    by_contra hne
    have hlt2 : s - 1 < e + Nat.find (hinf e) := by omega
    have h1 := nxt_ones f hone hinf e (s - 1 - e) (by omega)
    have : e + (s - 1 - e) = s - 1 := by omega
    rw [this] at h1
    omega

end ChainAux

namespace CycleAux

lemma hinf_cyc (w : List ℕ) (hw : w ≠ []) (c : ℕ) (hc : 2 ≤ cycLetter w c) (i : ℕ) :
    ∀ e, ∃ u, 2 ≤ (fun t => cycLetter w (i + t)) (e + u) := by
  intro e
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have hle : i + e + 1 ≤ w.length * (i + e + 1) := Nat.le_mul_of_pos_left _ hlen
  refine ⟨c + w.length * (i + e + 1) - (i + e), ?_⟩
  show 2 ≤ cycLetter w (i + (e + (c + w.length * (i + e + 1) - (i + e))))
  have h1 : i + (e + (c + w.length * (i + e + 1) - (i + e))) = c + w.length * (i + e + 1) := by
    omega
  rw [h1, cycLetter_congr w (c + w.length * (i + e + 1)) c
    (by rw [Nat.add_mul_mod_self_left])]
  exact hc

/-- One run of the cycle: the run identity at index `e`. -/
lemma run_ident (w : List ℕ) (H : CycHyp w) (e m b : ℕ)
    (hones : ∀ t, t < m → cycLetter w (e + t) = 1) (hb : cycLetter w (e + m) = b + 1) :
    2 ^ (List.replicate m 1 ++ [b + 1]).sum * cycX w (e + m + 1) =
      3 ^ (List.replicate m 1 ++ [b + 1]).length * cycX w e +
        syracuseAffineConstant (List.replicate m 1 ++ [b + 1]) := by
  have harc := arc_cyc w H e (m + 1)
  have hlist : (List.range (m + 1)).map (fun t => cycLetter w (e + t)) =
      List.replicate m 1 ++ [b + 1] := by
    rw [List.range_succ, List.map_append]
    congr 1
    · apply List.ext_getElem
      · simp
      · intro n h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hones n (by simpa using h1)
    · simp [hb]
  rw [hlist] at harc
  have := Brox.realizesArc_affine harc
  simpa [Nat.add_assoc] using this

end CycleAux

namespace CycleAux

lemma arc_records (w : List ℕ) (H : CycHyp w) (c : ℕ) (hc : 2 ≤ cycLetter w c)
    (i d Bn : ℕ) (hd : 1 ≤ d) (hstart : cycX w i ≤ Bn)
    (hlast : 2 ≤ cycLetter w (i + d - 1)) :
    (d : ℝ) ≤ Real.logb 2 ((Bn : ℝ) + 1) *
      (∑ t ∈ Finset.range d, (if 2 ≤ cycLetter w (i + t) then (1 : ℝ) else 0)) *
      Real.logb 2 3 ^ ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ cycLetter w (i + t + w.length - 1) ∧
          ∀ s : ℕ, s < t → 2 ≤ cycLetter w (i + s + w.length - 1) →
            cycX w (i + s) < cycX w (i + t))).card := by
  classical
  set f : ℕ → ℕ := fun t => cycLetter w (i + t) with hf
  have hone : ∀ t, 1 ≤ f t := fun t => cycLetter_pos w H.ne H.pos _
  have hinf : ∀ e, ∃ u, 2 ≤ f (e + u) := hinf_cyc w H.ne c hc i
  set n : ℕ → ℕ := ChainAux.seq f hinf with hn
  have hn0 : n 0 = 0 := rfl
  have hmono : StrictMono n := ChainAux.seq_strictMono f hinf
  have hfd : 2 ≤ f (d - 1) := by
    have e : i + (d - 1) = i + d - 1 := by omega
    simp only [hf]; rw [e]; exact hlast
  obtain ⟨r, hr⟩ := ChainAux.seq_cover f hone hinf d (Or.inr hfd)
  have hnr : n r = d := hr
  -- run data
  set mm : ℕ → ℕ := fun j => Nat.find (hinf (n j)) with hmm
  set bb : ℕ → ℕ := fun j => f (n j + mm j) - 1 with hbb
  have hnsucc : ∀ j, n (j + 1) = n j + mm j + 1 := fun j => rfl
  have hbigj : ∀ j, 2 ≤ f (n j + mm j) := fun j => Nat.find_spec (hinf (n j))
  have honesj : ∀ j t, t < mm j → cycLetter w (i + n j + t) = 1 := by
    intro j t ht
    have := ChainAux.nxt_ones f hone hinf (n j) t ht
    simp only [hf] at this
    rw [← add_assoc] at this
    exact this
  have hbj : ∀ j, cycLetter w (i + n j + mm j) = bb j + 1 := by
    intro j
    have h1 := hbigj j
    simp only [hf] at h1 ⊢
    rw [← add_assoc] at h1
    simp only [hbb, hf]
    rw [← add_assoc]
    omega
  have hrun : ∀ j, j < r →
      2 ^ (List.replicate (mm j) 1 ++ [bb j + 1]).sum * cycX w (i + n (j + 1)) =
        3 ^ (List.replicate (mm j) 1 ++ [bb j + 1]).length * cycX w (i + n j) +
          syracuseAffineConstant (List.replicate (mm j) 1 ++ [bb j + 1]) := by
    intro j _
    have e : i + n (j + 1) = i + n j + mm j + 1 := by rw [hnsucc]; ring
    rw [e]
    exact run_ident w H (i + n j) (mm j) (bb j) (honesj j) (hbj j)
  have h8 := low_return_record_rows (fun j => cycX w (i + n j)) mm bb r Bn
    (by simpa [hn0] using hstart) hrun
  -- sums
  have hsumN : ∀ r', ∑ j ∈ Finset.range r', (mm j + 1) = n r' := by
    intro r'
    induction r' with
    | zero => simp [hn0]
    | succ r' ih => rw [Finset.sum_range_succ, ih, hnsucc]; ring
  have hcount : ∀ r', ∑ t ∈ Finset.range (n r'), (if 2 ≤ f t then 1 else 0) = r' := by
    intro r'
    induction r' with
    | zero => simp [hn0]
    | succ r' ih =>
      have e : n (r' + 1) = n r' + (mm r' + 1) := by rw [hnsucc]; ring
      rw [e, Finset.sum_range_add, ih, Finset.sum_range_succ]
      have hz : ∑ u ∈ Finset.range (mm r'), (if 2 ≤ f (n r' + u) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have h1 := ChainAux.nxt_ones f hone hinf (n r') u (Finset.mem_range.mp hu)
        rw [h1]; simp
      rw [hz, if_pos (hbigj r')]
  have hdsum : (∑ j ∈ Finset.range r, (mm j + 1)) = d := by rw [hsumN, hnr]
  have hrcount : (r : ℝ) = ∑ t ∈ Finset.range d, (if 2 ≤ cycLetter w (i + t) then (1 : ℝ) else 0) := by
    have h := hcount r
    rw [hnr] at h
    have h' : ((∑ t ∈ Finset.range d, (if 2 ≤ f t then 1 else 0) : ℕ) : ℝ) = (r : ℝ) := by
      rw [h]
    rw [← h']
    push_cast
    rfl
  -- record injection
  have hinj : ((Finset.Ico 1 r).filter (fun q => ∀ k < q,
        cycX w (i + n k) < cycX w (i + n q))).card ≤
      ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ cycLetter w (i + t + w.length - 1) ∧
          ∀ s : ℕ, s < t → 2 ≤ cycLetter w (i + s + w.length - 1) →
            cycX w (i + s) < cycX w (i + t))).card := by
    apply Finset.card_le_card_of_injOn n
    · intro q hq
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico] at hq
      obtain ⟨⟨hq1, hqr⟩, hqrec⟩ := hq
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
      have hnq : n q < d := by rw [← hnr]; exact hmono hqr
      have hnq0 : 0 < n q := by
        have := hmono (show 0 < q by omega)
        rwa [hn0] at this
      refine ⟨hnq, hnq0, ?_, ?_⟩
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have hb := ChainAux.nxt_big f hinf (n q')
        have e1 : n (q' + 1) = ChainAux.nxt f hinf (n q') := rfl
        rw [← e1] at hb
        have e2 : i + n (q' + 1) + w.length - 1 = (i + (n (q' + 1) - 1)) + w.length := by omega
        rw [e2, cycLetter_congr w _ (i + (n (q' + 1) - 1)) (by rw [Nat.add_mod_right])]
        exact hb
      · intro s hs hse
        have hcov : s = 0 ∨ 2 ≤ f (s - 1) := by
          by_cases hs0 : s = 0
          · exact Or.inl hs0
          · right
            have e3 : i + s + w.length - 1 = (i + (s - 1)) + w.length := by omega
            rw [e3, cycLetter_congr w _ (i + (s - 1)) (by rw [Nat.add_mod_right])] at hse
            exact hse
        obtain ⟨k, hk⟩ := ChainAux.seq_cover f hone hinf s hcov
        have hkn : n k = s := hk
        have hkq : k < q := by
          have : n k < n q := by rw [hkn]; exact hs
          exact hmono.lt_iff_lt.mp this
        have := hqrec k hkq
        rwa [hkn] at this
    · intro q1 _ q2 _ h
      exact hmono.injective h
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  have hL0 : 0 ≤ Real.logb 2 ((Bn : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ Bn := by positivity
    linarith
  have hr0 : (0 : ℝ) ≤ r := by positivity
  beta_reduce at h8
  rw [← hrcount]
  calc (d : ℝ) = ((∑ j ∈ Finset.range r, (mm j + 1) : ℕ) : ℝ) := by rw [hdsum]
    _ ≤ _ := h8
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ hinj) (mul_nonneg hL0 hr0)

end CycleAux

namespace CycleAux

lemma chain9 (w : List ℕ) (H : CycHyp w) (c : ℕ) (hc : 2 ≤ cycLetter w c) (R Bn : ℕ)
    (lowRun : ℕ → Prop)
    (hlow : ∀ i, lowRun i ↔ (i < w.length ∧ 2 ≤ cycLetter w (i + w.length - 1) ∧ cycX w i ≤ Bn))
    (HR : ∀ i d : ℕ, lowRun i → 1 ≤ d → d ≤ w.length → lowRun ((i + d) % w.length) →
      (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) →
      ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ w.getD ((i + t + w.length - 1) % w.length) 0 ∧
          ∀ s : ℕ, s < t → 2 ≤ w.getD ((i + s + w.length - 1) % w.length) 0 →
            cycX w (i + s) < cycX w (i + t))).card ≤ R) :
    ∀ n a : ℕ, 1 ≤ n → n ≤ w.length → lowRun (a % w.length) → lowRun ((a + n) % w.length) →
      (n : ℝ) ≤ Real.logb 2 ((Bn : ℝ) + 1) * Real.logb 2 3 ^ R *
        ∑ t ∈ Finset.range n, (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0) := by
  classical
  have hlen : 0 < w.length := List.length_pos_iff.mpr H.ne
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  have hL0 : 0 ≤ Real.logb 2 ((Bn : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ Bn := by positivity
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h1 hnp hlowa hlown
    have hex : ∃ d, 1 ≤ d ∧ d ≤ n ∧ lowRun ((a + d) % w.length) := ⟨n, h1, le_rfl, hlown⟩
    obtain ⟨hd1, hdn, hdlow⟩ := Nat.find_spec hex
    have hmin : ∀ t, t < Nat.find hex → ¬ (1 ≤ t ∧ t ≤ n ∧ lowRun ((a + t) % w.length)) :=
      fun t ht => Nat.find_min hex ht
    generalize Nat.find hex = d at hd1 hdn hdlow hmin
    have hmidlow : ∀ t, 0 < t → t < d → ¬ lowRun ((a + t) % w.length) := by
      intro t ht0 htd hl
      exact hmin t htd ⟨ht0, by omega, hl⟩
    have hcard := HR (a % w.length) d hlowa hd1 (by omega)
      (by rw [Nat.mod_add_mod]; exact hdlow)
      (by intro t ht0 htd; rw [Nat.mod_add_mod]; exact hmidlow t ht0 htd)
    -- the arc bound
    have hstart : cycX w (a % w.length) ≤ Bn := ((hlow _).mp hlowa).2.2
    have hlast : 2 ≤ cycLetter w (a % w.length + d - 1) := by
      have h0 := ((hlow _).mp (by rw [Nat.mod_add_mod]; exact hdlow :
        lowRun ((a % w.length + d) % w.length))).2.1
      rw [letter_mod_shift w H.ne] at h0
      have e : a % w.length + d + w.length - 1 = (a % w.length + d - 1) + w.length := by omega
      rw [e] at h0
      rwa [cycLetter_congr w (a % w.length + d - 1 + w.length) (a % w.length + d - 1)
        (by rw [Nat.add_mod_right])] at h0
    have harc := arc_records w H c hc (a % w.length) d Bn hd1 hstart hlast
    have hsumeq : ∑ t ∈ Finset.range d, (if 2 ≤ cycLetter w (a % w.length + t) then (1 : ℝ) else 0) =
        ∑ t ∈ Finset.range d, (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [cycLetter_congr w (a % w.length + t) (a + t) (by rw [Nat.mod_add_mod])]
    rw [hsumeq] at harc
    have hr0 : (0 : ℝ) ≤ ∑ t ∈ Finset.range d, (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
    have hpowle : Real.logb 2 3 ^ ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ w.getD ((a % w.length + t + w.length - 1) % w.length) 0 ∧
          ∀ s : ℕ, s < t → 2 ≤ w.getD ((a % w.length + s + w.length - 1) % w.length) 0 →
            cycX w (a % w.length + s) < cycX w (a % w.length + t))).card ≤ Real.logb 2 3 ^ R :=
      pow_le_pow_right₀ hδ hcard
    have hd : (d : ℝ) ≤ Real.logb 2 ((Bn : ℝ) + 1) * Real.logb 2 3 ^ R *
        ∑ t ∈ Finset.range d, (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0) := by
      refine harc.trans ?_
      have := mul_le_mul_of_nonneg_left hpowle (mul_nonneg hL0 hr0)
      calc _ ≤ _ := this
        _ = _ := by ring
    by_cases hdn' : d = n
    · rw [← hdn']; exact hd
    · have hlt : n - d < n := by omega
      have hih := ih (n - d) hlt (a + d) (by omega) (by omega) hdlow
        (by have e : a + d + (n - d) = a + n := by omega
            rw [e]; exact hlown)
      have hsplit := Finset.sum_range_add (fun t => (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0))
        d (n - d)
      have e : d + (n - d) = n := by omega
      rw [e] at hsplit
      rw [hsplit]
      have hsh : ∑ x ∈ Finset.range (n - d),
          (if 2 ≤ cycLetter w (a + (d + x)) then (1 : ℝ) else 0) =
          ∑ t ∈ Finset.range (n - d), (if 2 ≤ cycLetter w (a + d + t) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [show a + (d + t) = a + d + t by ring]
      rw [hsh]
      have : ((n : ℕ) : ℝ) = (d : ℝ) + ((n - d : ℕ) : ℝ) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [this]
      nlinarith [hd, hih]

end CycleAux

/-- Low-return record dichotomy (LCR_R) for an ordinary Syracuse cycle word `w`.
`X m = C (w.rotate m) / D` is the cycle state at index `m`, a run entry is an index whose cyclically
previous letter is `≥ 2`, and `lowRun i` means: `i < p`, `i` is a run entry and `X i ≤ 2 ^ 100 * p ^ 76`.
An arc `(i, d)` between consecutive low run entries has a fresh record at `t` (`0 < t < d`) if `i + t`
is a run entry and `X (i + t)` exceeds `X (i + s)` for all earlier run entries `i + s`, `s < t`.
Either some low return has more than `R` fresh records, or `p ≤ h δ ^ R log₂ (B + 1)`,
`δ = log₂ 3`, `B = 2 ^ 100 * p ^ 76`, `h` the number of letters `≥ 2`. -/
theorem solution (w : List ℕ) (R : ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (hbaseline : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hpade : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3)
    (X : ℕ → ℕ)
    (hX : ∀ m : ℕ, X m = syracuseAffineConstant (w.rotate m) / (2 ^ w.sum - 3 ^ w.length))
    (lowRun : ℕ → Prop)
    (hlow : ∀ i : ℕ, lowRun i ↔ (i < w.length ∧
      2 ≤ w.getD ((i + w.length - 1) % w.length) 0 ∧ X i ≤ 2 ^ 100 * w.length ^ 76)) :
    (∃ i d : ℕ, lowRun i ∧ 1 ≤ d ∧ d ≤ w.length ∧ lowRun ((i + d) % w.length) ∧
        (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) ∧
        R < ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ w.getD ((i + t + w.length - 1) % w.length) 0 ∧
          ∀ s : ℕ, s < t → 2 ≤ w.getD ((i + s + w.length - 1) % w.length) 0 →
            X (i + s) < X (i + t))).card) ∨
    ((w.length : ℝ) ≤ ((w.filter (fun a => 2 ≤ a)).length : ℝ) * Real.logb 2 3 ^ R *
        Real.logb 2 ((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76 + 1)) := by
  classical
  by_cases hA : ∃ i d : ℕ, lowRun i ∧ 1 ≤ d ∧ d ≤ w.length ∧ lowRun ((i + d) % w.length) ∧
        (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) ∧
        R < ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ w.getD ((i + t + w.length - 1) % w.length) 0 ∧
          ∀ s : ℕ, s < t → 2 ≤ w.getD ((i + s + w.length - 1) % w.length) 0 →
            X (i + s) < X (i + t))).card
  · exact Or.inl hA
  right
  have hXe : X = CycleAux.cycX w := funext fun m => hX m
  subst hXe
  have HR : ∀ i d : ℕ, lowRun i → 1 ≤ d → d ≤ w.length → lowRun ((i + d) % w.length) →
      (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) →
      ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ w.getD ((i + t + w.length - 1) % w.length) 0 ∧
          ∀ s : ℕ, s < t → 2 ≤ w.getD ((i + s + w.length - 1) % w.length) 0 →
            CycleAux.cycX w (i + s) < CycleAux.cycX w (i + t))).card ≤ R := by
    intro i d h1 h2 h3 h4 h5
    by_contra hc
    exact hA ⟨i, d, h1, h2, h3, h4, h5, not_le.mp hc⟩
  have hne : w ≠ [] := by
    rintro rfl
    simp at hgap
  have H : CycleAux.CycHyp w := ⟨hne, hpositive, hgap, hcycle, hbaseline⟩
  have hlen : 0 < w.length := List.length_pos_iff.mpr hne
  set Bn : ℕ := 2 ^ 100 * w.length ^ 76 with hBn
  have hlow' : ∀ i, lowRun i ↔
      (i < w.length ∧ 2 ≤ CycleAux.cycLetter w (i + w.length - 1) ∧ CycleAux.cycX w i ≤ Bn) :=
    fun i => hlow i
  obtain ⟨i0, hi0, hi0b, hi0X⟩ := CycleAux.exists_low w H hpade
  have hlowi0 : lowRun i0 := (hlow' i0).mpr ⟨hi0, hi0b, hi0X⟩
  have hchain := CycleAux.chain9 w H (i0 + w.length - 1) hi0b R Bn lowRun hlow' HR
    w.length i0 hlen le_rfl
    (by rw [Nat.mod_eq_of_lt hi0]; exact hlowi0)
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi0]; exact hlowi0)
  have hcount : ∑ t ∈ Finset.range w.length,
      (if 2 ≤ CycleAux.cycLetter w (i0 + t) then (1 : ℝ) else 0) =
      ((w.filter (fun a => 2 ≤ a)).length : ℝ) := by
    have hnat : ∑ t ∈ Finset.range w.length,
        (if 2 ≤ CycleAux.cycLetter w (i0 + t) then 1 else 0) =
        (w.filter (fun a => 2 ≤ a)).length := by
      rw [CycleAux.sum_shift (fun m => if 2 ≤ CycleAux.cycLetter w m then 1 else 0) w.length
        (fun m => by
          try dsimp only
          rw [CycleAux.cycLetter_congr w (m + w.length) m (by rw [Nat.add_mod_right])]) i0]
      rw [CycleAux.count_getD w]
      apply Finset.sum_congr rfl
      intro t ht
      unfold CycleAux.cycLetter
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
    rw [← hnat]
    push_cast
    rfl
  rw [hcount] at hchain
  have hBcast : ((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76) = (Bn : ℝ) := by
    rw [hBn]; push_cast; ring
  rw [hBcast]
  calc (w.length : ℝ) ≤ _ := hchain
    _ = _ := by ring
