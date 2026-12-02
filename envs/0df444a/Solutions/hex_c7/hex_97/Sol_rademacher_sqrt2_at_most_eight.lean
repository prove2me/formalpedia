-- Prove2me | solution 1 for rademacher_sqrt2_at_most_eight
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T11:35:29.057038+00:00
-- url     : https://prove2.me/submissions/7f2b1179-3e0e-478f-9e5a-0a819778751c

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private abbrev Coordinate := Fin 8
private abbrev Outcome := Fin 256
private abbrev Weights := Coordinate → ℝ
private abbrev Coefficients := Coordinate → ℤ

/-- An outcome's most significant bit selects the first sign. -/
private def signs (k : Outcome) (i : Coordinate) : ℤ :=
  if k.val / 2 ^ (7 - i.val) % 2 = 0 then 1 else -1

private noncomputable def dot (a : Weights) (b : Coefficients) : ℝ :=
  ∑ i, a i * (b i : ℝ)

private def prefixTotal (b : Coefficients) (k : Coordinate) : ℤ :=
  ∑ i : Coordinate, if i ≤ k then b i else 0

private def vectorData (b : Coefficients) : List ℤ :=
  [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]

private theorem prefix_data (b : Coefficients) (j : Coordinate) :
    prefixTotal b j = ((vectorData b).take (j.val + 1)).sum := by
  fin_cases j <;> norm_num [prefixTotal, vectorData, Fin.sum_univ_succ, Fin.le_def,
    Fin.val_succ, Fin.val_zero]
  all_goals rfl

private def prefixCheck (b c : Coefficients) : Bool :=
  let left := vectorData b
  let right := vectorData c
  (List.range 8).all fun i => decide ((left.take (i + 1)).sum ≤ (right.take (i + 1)).sum)

private theorem prefixCheck_sound {b c : Coefficients} (h : prefixCheck b c = true) :
    ∀ i, prefixTotal b i ≤ prefixTotal c i := by
  intro i
  rw [prefix_data, prefix_data]
  exact of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

private def normSquares (c : Coefficients) : ℤ := ((vectorData c).map (· ^ 2)).sum

private theorem normSquares_eq (c : Coefficients) : normSquares c = ∑ i, c i ^ 2 := by
  simp only [normSquares, vectorData, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rfl

private noncomputable def decrement (a : Weights) (i : Coordinate) : ℝ :=
  if h : i.val + 1 < 8 then a i - a ⟨i.val + 1, h⟩ else a i

private theorem dot_prefix (a : Weights) (b : Coefficients) :
    dot a b = ∑ i, decrement a i * (prefixTotal b i : ℝ) := by
  simp only [dot, decrement, prefixTotal, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Fin.le_def]
  push_cast
  ring

private theorem dot_le_of_prefix_le (a : Weights) (b c : Coefficients)
    (hanti : Antitone a) (hnonneg : ∀ i, 0 ≤ a i)
    (h : ∀ i, prefixTotal b i ≤ prefixTotal c i) : dot a b ≤ dot a c := by
  have hn (i : Coordinate) : 0 ≤ decrement a i := by
    unfold decrement
    split
    · exact sub_nonneg.mpr (hanti (by simp [Fin.le_def]))
    · exact hnonneg i
  rw [dot_prefix, dot_prefix]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h i) (hn i))

/-- The integer weights specify a nonnegative linear combination of outcomes. -/
private abbrev Combination := List (Outcome × ℕ)

private def mass (rows : Combination) : ℕ := (rows.map Prod.snd).sum

private def coefficients (rows : Combination) (i : Coordinate) : ℤ :=
  (rows.map (fun p => (p.2 : ℤ) * signs p.1 i)).sum

private theorem dot_combination (a : Weights) (rows : Combination) :
    dot a (coefficients rows) =
      (rows.map (fun p => (p.2 : ℝ) * dot a (signs p.1))).sum := by
  induction rows with
  | nil => simp [dot, coefficients]
  | cons p tail ih =>
      have heq : dot a (coefficients (p :: tail)) =
          (p.2 : ℝ) * dot a (signs p.1) + dot a (coefficients tail) := by
        simp only [dot, coefficients, List.map_cons, List.sum_cons, Int.cast_add,
          Int.cast_mul, Int.cast_natCast, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq, ih]
      rfl

private theorem combination_exceeds (a : Weights) (rows : Combination)
    (h : ∀ p ∈ rows, Real.sqrt 2 < dot a (signs p.1)) :
    (mass rows : ℝ) * Real.sqrt 2 ≤ dot a (coefficients rows) ∧
      (0 < mass rows → (mass rows : ℝ) * Real.sqrt 2 < dot a (coefficients rows)) := by
  rw [dot_combination]
  induction rows with
  | nil => simp [mass]
  | cons p rows ih =>
    obtain ⟨hle, hlt⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self)
    have hnonneg : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have hm : mass (p :: rows) = p.2 + mass rows := rfl
    simp only [hm, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left hp.le hnonneg) hle
    · intro hpos
      by_cases hz : 0 < p.2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp (by exact_mod_cast hz)) hle
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.le hnonneg)
          (hlt (by omega))

/-- Candidate upper vectors are computed by pooling adjacent increasing block means. -/
private def addBlock (block : ℤ × ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [block]
  | previous :: rest =>
    if previous.1 * (block.2 : ℤ) < block.1 * (previous.2 : ℤ) then
      addBlock (previous.1 + block.1, previous.2 + block.2) rest
    else block :: previous :: rest

private def scaledMajorant (b : Coefficients) (i : Coordinate) : ℤ :=
  let blocks := ((vectorData b).foldl (fun last x => addBlock (x, 1) last) []).reverse
  let values := blocks.flatMap fun p =>
    List.replicate p.2 (max 0 (840 * p.1 / (p.2 : ℤ)))
  values[i.val]?.getD 0

private def blocksCombination (rows : Combination) : Bool :=
  let b := coefficients rows
  let scaled := fun i => 840 * b i
  let c := scaledMajorant b
  decide (0 < mass rows) &&
    prefixCheck scaled c &&
    decide (normSquares c ≤ 2 * (840 * (mass rows : ℤ)) ^ 2)

private theorem combination_impossible (a : Weights) (rows : Combination)
    (ha : ∑ i, a i ^ 2 = 1) (hm : Antitone a) (hn : ∀ i, 0 ≤ a i)
    (hc : blocksCombination rows = true) :
    ¬ (∀ p ∈ rows, Real.sqrt 2 < dot a (signs p.1)) := by
  intro hall
  simp only [blocksCombination, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hpos, hpref⟩, hnorm⟩ := hc
  let scale : ℝ := 840 * (mass rows : ℝ)
  let c := scaledMajorant (coefficients rows)
  have hlo := (combination_exceeds a rows hall).2 hpos
  have hu := dot_le_of_prefix_le a (fun i => 840 * coefficients rows i) c hm hn
    (prefixCheck_sound hpref)
  have heq : dot a (fun i => 840 * coefficients rows i) = 840 * dot a (coefficients rows) := by
    simp only [dot, Finset.mul_sum, Int.cast_mul, Int.cast_ofNat]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq] at hu
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hlarge : scale * Real.sqrt 2 < dot a c := by
    calc
      scale * Real.sqrt 2 = 840 * ((mass rows : ℝ) * Real.sqrt 2) := by dsimp [scale]; ring
      _ < 840 * dot a (coefficients rows) := by linarith
      _ ≤ dot a c := hu
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (scale * Real.sqrt 2) ^ 2 = 2 * scale ^ 2 := by
    rw [mul_pow, hsqrt]; ring
  have hlarge' := sq_lt_sq' (show -(dot a c) < scale * Real.sqrt 2 by
    have := mul_pos hscale (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
    linarith) hlarge
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Coordinate)
    a (fun i => (c i : ℝ))
  rw [ha] at hcs
  have hb : (∑ i, (c i : ℝ) ^ 2) ≤ 2 * scale ^ 2 := by
    have hn' : ((∑ i, c i ^ 2 : ℤ) : ℝ) ≤
        ((2 * (840 * (mass rows : ℤ)) ^ 2 : ℤ) : ℝ) := by
      apply Int.cast_le.mpr
      rw [← normSquares_eq]
      exact hnorm
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      scale] using hn'
  change (dot a c) ^ 2 ≤ 1 * (∑ i, (c i : ℝ)^2) at hcs
  linarith

private def impliesOutcome (i j : Outcome) : Bool := prefixCheck (signs i) (signs j)

private def incompatible (i j : Outcome) : Bool :=
  blocksCombination [(i, 1), (j, 1)]

/-- Masks of pairwise exclusions and implications at a split. -/
private structure Rules where
  pivot : Outcome
  exclusive : ℕ
  required : ℕ
  forbidden : ℕ

private def validRules (possible : List Outcome) (r : Rules) : Bool :=
  possible.all fun j =>
    (!r.exclusive.testBit j.val || incompatible r.pivot j) &&
    (!r.required.testBit j.val || impliesOutcome r.pivot j) &&
    (!r.forbidden.testBit j.val || impliesOutcome j r.pivot)

/-- Every mask used at a split carries its arithmetic verification. -/
private structure CheckedRules (possible : List Outcome) extends Rules where
  valid : validRules possible toRules = true

/-- Each node either splits on one outcome or certifies that a branch can stop. -/
private inductive Search
    (possible : List Outcome)
  | small
  | inconsistent (outcome : Outcome)
  | combination (rows : Combination) (valid : blocksCombination rows = true)
  | split (rules : CheckedRules possible) (present absent : Search possible)

private def check {possible : List Outcome} :
    Search possible → List Outcome → List Outcome → Bool
  | .small, upper, _ => decide (upper.length ≤ 32)
  | .inconsistent i, upper, lower => lower.contains i && !(upper.contains i)
  | .combination rows _, _, lower => rows.all (fun p => lower.contains p.1)
  | .split r positive negative, upper, lower =>
    check positive (upper.filter fun j => !r.exclusive.testBit j.val)
      (lower ++ possible.filter fun j => r.required.testBit j.val) &&
    check negative (upper.filter fun j => !r.forbidden.testBit j.val) lower

private theorem check_sound {possible : List Outcome} (t : Search possible) (a : Weights)
    (ha : ∑ i, a i ^ 2 = 1) (hm : Antitone a) (hn : ∀ i, 0 ≤ a i) :
    ∀ (upper lower : List Outcome), check t upper lower = true →
      (∀ j ∈ upper, j ∈ possible) →
      (∀ i, Real.sqrt 2 < dot a (signs i) → i ∈ upper) →
      (∀ i ∈ lower, Real.sqrt 2 < dot a (signs i)) →
      ((Finset.univ : Finset Outcome).filter
        (fun i => Real.sqrt 2 < dot a (signs i))).card ≤ 32 := by
  classical
  have himp (i j : Outcome) (h : impliesOutcome i j = true)
      (hi : Real.sqrt 2 < dot a (signs i)) : Real.sqrt 2 < dot a (signs j) :=
    hi.trans_le (dot_le_of_prefix_le a _ _ hm hn (prefixCheck_sound h))
  induction t with
  | small =>
      intro upper lower hv _ hu _
      have hlen : upper.length ≤ 32 := of_decide_eq_true hv
      have hsubset :
          ((Finset.univ : Finset Outcome).filter fun i => Real.sqrt 2 < dot a (signs i))
            ⊆ upper.toFinset := by
        intro i hi
        exact List.mem_toFinset.mpr (hu i (Finset.mem_filter.mp hi).2)
      exact (Finset.card_le_card hsubset).trans ((List.toFinset_card_le upper).trans hlen)
  | inconsistent i =>
      intro upper lower hv _ hu hl
      simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_true_eq, decide_eq_false_iff_not] at hv
      exact False.elim (hv.2 (hu i (hl i hv.1)))
  | combination rows hvalid =>
      intro upper lower hv _ _ hl
      simp only [check, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at hv
      exact (combination_impossible a rows ha hm hn hvalid
        (fun p hp => hl p.1 (hv p hp))).elim
  | split r positive negative ihp ihn =>
      intro upper lower hv hsub hu hl
      simp only [check, Bool.and_eq_true] at hv
      have hmask := r.valid
      simp only [validRules, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hmask
      by_cases hi : Real.sqrt 2 < dot a (signs r.pivot)
      · apply ihp _ _ hv.1
        · exact fun j hj => hsub j (List.mem_filter.mp hj).1
        · intro j hj
          refine List.mem_filter.mpr ⟨hu j hj, ?_⟩
          simp only [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro hbit
          rcases (hmask j (hsub j (hu j hj))).1.1 with hno | hbad
          · simp [hbit] at hno
          · exact combination_impossible a [(r.pivot, 1), (j, 1)] ha hm hn hbad
              (by simpa using And.intro hi hj)
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact hl j hj
          · obtain ⟨hj, hbit⟩ := List.mem_filter.mp hj
            rcases (hmask j hj).1.2 with hno | himplies
            · simp [hbit] at hno
            · exact himp r.pivot j himplies hi
      · apply ihn _ _ hv.2 _ _ hl
        · exact fun j hj => hsub j (List.mem_filter.mp hj).1
        · intro j hj
          refine List.mem_filter.mpr ⟨hu j hj, ?_⟩
          simp only [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro hbit
          rcases (hmask j (hsub j (hu j hj))).2 with hno | himplies
          · simp [hbit] at hno
          · exact hi (himp j r.pivot himplies hj)

private theorem all_possible (possible : List Outcome)
    (valid : (List.finRange 256).all
      (fun i => possible.contains i || blocksCombination [(i, 1)]) = true)
    (a : Weights) (ha : ∑ i, a i ^ 2 = 1)
    (hm : Antitone a) (hn : ∀ i, 0 ≤ a i) (i : Outcome)
    (hi : Real.sqrt 2 < dot a (signs i)) : i ∈ possible := by
  simp only [List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at valid
  rcases valid i (by simp) with hmem | hout
  · exact hmem
  · exact (combination_impossible a [(i, 1)] ha hm hn hout (by simpa using hi)).elim

private noncomputable def boolSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def tailCount {n : ℕ} (a : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun e : Fin n → Bool =>
    Real.sqrt 2 < ∑ i, a i * boolSign (e i)).card

private def boolDigit : Fin 2 ≃ Bool := finTwoEquiv.trans (Equiv.swap false true)

private def outcomes : Outcome ≃ (Coordinate → Bool) :=
  (finFunctionFinEquiv (m := 2) (n := 8)).symm.trans
    (Equiv.arrowCongr Fin.revPerm boolDigit)

private theorem signs_eq (k : Outcome) (i : Coordinate) :
    (signs k i : ℝ) = boolSign (outcomes k i) := by
  let d : Fin 2 := finFunctionFinEquiv.symm k i.rev
  have hd : d.val = k.val / 2 ^ (7 - i.val) % 2 := by
    change k.val / 2 ^ i.rev.val % 2 = _
    have hrev : 8 - (i.val + 1) = 7 - i.val := by omega
    rw [Fin.val_rev, hrev]
  have h : ∀ d : Fin 2, (if d.val = 0 then (1 : ℤ) else -1 : ℤ) =
      (if boolDigit d then 1 else -1 : ℤ) := by decide
  change ((if k.val / 2 ^ (7 - i.val) % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) =
    (if boolDigit d then 1 else -1)
  rw [← hd, h d]
  split <;> norm_num

private theorem card_filter_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩

private theorem sorted_count (possible : List Outcome) (certificate : Search possible)
    (hcertificate : check certificate possible [] = true)
    (valid : (List.finRange 256).all
      (fun i => possible.contains i || blocksCombination [(i, 1)]) = true)
    (a : Weights) (ha : ∑ i, a i ^ 2 = 1) (hm : Antitone a) (hn : ∀ i, 0 ≤ a i) :
    tailCount a ≤ 32 := by
  have h := check_sound certificate a ha hm hn possible [] hcertificate
    (fun _ h => h) (all_possible possible valid a ha hm hn) (by simp)
  have he := card_filter_equiv outcomes
    (fun e => Real.sqrt 2 < ∑ i, a i * boolSign (e i))
  simp only [← signs_eq] at he
  change _ = tailCount a at he
  rw [← he]
  exact h

private theorem count_eight (possible : List Outcome) (certificate : Search possible)
    (hcertificate : check certificate possible [] = true)
    (valid : (List.finRange 256).all
      (fun i => possible.contains i || blocksCombination [(i, 1)]) = true)
    (a : Weights) (ha : ∑ i, a i ^ 2 = 1) : tailCount a ≤ 32 := by
  classical
  let σ : Equiv.Perm Coordinate := Tuple.sort fun i => -|a i|
  let w : Weights := fun i => |a (σ i)|
  have hm : Antitone w := by
    intro i j hij
    have h := Tuple.monotone_sort (fun k : Coordinate => -|a k|) hij
    exact neg_le_neg_iff.mp h
  have hn (i : Coordinate) : 0 ≤ w i := abs_nonneg _
  have hw : ∑ i, w i ^ 2 = 1 := by
    simp only [w, sq_abs]
    rw [Equiv.sum_comp σ (fun i => a i ^ 2)]
    exact ha
  let flip (i : Coordinate) : Equiv.Perm Bool :=
    if a (σ i) < 0 then Equiv.swap false true else Equiv.refl Bool
  let e : (Coordinate → Bool) ≃ (Coordinate → Bool) :=
    (Equiv.arrowCongr σ.symm (Equiv.refl Bool)).trans
      (Equiv.piCongrRight flip)
  have he (f : Coordinate → Bool) :
      ∑ i, w i * boolSign (e f i) = ∑ i, a i * boolSign (f i) := by
    rw [← Equiv.sum_comp σ (fun i => a i * boolSign (f i))]
    apply Finset.sum_congr rfl
    intro i _
    change |a (σ i)| * boolSign (flip i (f (σ i))) = a (σ i) * boolSign (f (σ i))
    unfold flip
    by_cases h : a (σ i) < 0
    · rw [if_pos h, abs_of_neg h]
      cases f (σ i) <;> simp [boolSign]
    · rw [if_neg h, abs_of_nonneg (le_of_not_gt h)]
      rfl
  have hcards := card_filter_equiv e (fun f => Real.sqrt 2 < ∑ i, w i * boolSign (f i))
  simp only [he] at hcards
  change tailCount a = tailCount w at hcards
  rw [hcards]
  exact sorted_count possible certificate hcertificate valid w hw hm hn

private theorem padding (n m : ℕ) (a : Fin n → ℝ) :
    tailCount (Fin.addCases a (fun _ : Fin m => (0 : ℝ))) = tailCount a * 2 ^ m := by
  classical
  let e : ((Fin n → Bool) × (Fin m → Bool)) ≃ (Fin (n + m) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))
  let a' : Fin (n + m) → ℝ := Fin.addCases a (fun _ : Fin m => 0)
  have he (f : (Fin n → Bool) × (Fin m → Bool)) :
      ∑ i, a' i * boolSign (e f i) = ∑ i, a i * boolSign (f.1 i) := by
    rcases f with ⟨f, g⟩
    rw [Fin.sum_univ_add]
    simp [e, a', Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  have hcards := card_filter_equiv e (fun f => Real.sqrt 2 < ∑ i, a' i * boolSign (f i))
  change tailCount a' = _
  change _ = tailCount a' at hcards
  rw [← hcards]
  simp only [he]
  have hp :
      (Finset.univ.filter fun f : (Fin n → Bool) × (Fin m → Bool) =>
        Real.sqrt 2 < ∑ i, a i * boolSign (f.1 i)) =
      (Finset.univ.filter fun f : Fin n → Bool =>
        Real.sqrt 2 < ∑ i, a i * boolSign (f i)) ×ˢ Finset.univ := by
    ext f
    simp
  rw [hp, Finset.card_product]
  simp [tailCount]

/-- The 57 outcomes that pass the single-outcome check. -/
private def possible : List Outcome := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 48, 49, 64, 65, 66, 67, 68, 72, 80, 96, 128, 129, 130, 131, 132]
private theorem possible_valid : (List.finRange 256).all
    (fun i => possible.contains i || blocksCombination [(i, 1)]) = true := by
  decide +kernel

private def rule0 : CheckedRules possible :=
  ⟨⟨0, 0, 1, 10548753374628321744098913180585151168511⟩, by decide +kernel⟩
private def rule1 : CheckedRules possible :=
  ⟨⟨1, 0, 3, 10548753374628321744098913180585151168510⟩, by decide +kernel⟩
private def rule2 : CheckedRules possible :=
  ⟨⟨2, 0, 7, 10548753374628321744098913180585151168508⟩, by decide +kernel⟩
private def rule3 : CheckedRules possible :=
  ⟨⟨3, 0, 15, 10208471007707383280617091829075378372328⟩, by decide +kernel⟩
private def rule4 : CheckedRules possible :=
  ⟨⟨4, 0, 23, 10548753374628321744098913180585151168496⟩, by decide +kernel⟩
private def rule5 : CheckedRules possible :=
  ⟨⟨5, 0, 63, 10208471007707383280617091829075378372320⟩, by decide +kernel⟩
private def rule6 : CheckedRules possible :=
  ⟨⟨6, 0, 127, 9527906273865506353653449126055832779968⟩, by decide +kernel⟩
private def rule7 : CheckedRules possible :=
  ⟨⟨7, 79229371440083952222718656512, 255, 2722258935367507707854571378193507870848⟩, by decide +kernel⟩
private def rule8 : CheckedRules possible :=
  ⟨⟨8, 0, 279, 10548753374628321744098913180585151168256⟩, by decide +kernel⟩
private def rule9 : CheckedRules possible :=
  ⟨⟨9, 0, 831, 10208471007707383280617091829075378372096⟩, by decide +kernel⟩
private def rule10 : CheckedRules possible :=
  ⟨⟨10, 0, 1919, 9527906273865506353653449126055832779776⟩, by decide +kernel⟩
private def rule11 : CheckedRules possible :=
  ⟨⟨11, 79229371440083952222718656512, 4095, 2722258935367507707854571378193507870720⟩, by decide +kernel⟩
private def rule12 : CheckedRules possible :=
  ⟨⟨12, 0, 6015, 5444517870814244791871592907938559225856⟩, by decide +kernel⟩
private def rule13 : CheckedRules possible :=
  ⟨⟨13, 79229371440083952222718656512, 16383, 566115325501440⟩, by decide +kernel⟩
private def rule14 : CheckedRules possible :=
  ⟨⟨14, 79229371440084515172672077824, 32767, 828874211328⟩, by decide +kernel⟩
private def rule15 : CheckedRules possible :=
  ⟨⟨15, 79229371440084796647648788480, 65535, 553656549376⟩, by decide +kernel⟩
private def rule16 : CheckedRules possible :=
  ⟨⟨16, 0, 65815, 10548753374628321744098913180585151102976⟩, by decide +kernel⟩
private def rule17 : CheckedRules possible :=
  ⟨⟨17, 0, 197439, 10208471007707383280617091829075378307072⟩, by decide +kernel⟩
private def rule18 : CheckedRules possible :=
  ⟨⟨18, 0, 460671, 9527906273865506353653449126055832715264⟩, by decide +kernel⟩
private def rule19 : CheckedRules possible :=
  ⟨⟨19, 5444517870814244791871592059180008079360, 987135, 2722258935367507707854571378193507811328⟩, by decide +kernel⟩
private def rule20 : CheckedRules possible :=
  ⟨⟨20, 2722258935367507707854570812043822104576, 1513343, 5444517870814244791871592907938559164416⟩, by decide +kernel⟩
private def rule21 : CheckedRules possible :=
  ⟨⟨21, 9527906273865506353653448277245741236224, 4145151, 566115325444096⟩, by decide +kernel⟩
private def rule22 : CheckedRules possible :=
  ⟨⟨22, 10208471007707383280617091545405673439232, 8355839, 828874162176⟩, by decide +kernel⟩
private def rule23 : CheckedRules possible :=
  ⟨⟨23, 10548753374628321744098913179485639540736, 16777215, 553656516608⟩, by decide +kernel⟩
private def rule24 : CheckedRules possible :=
  ⟨⟨24, 2722258935367507707854570812593577918464, 18290559, 79229376162451282820107075584⟩, by decide +kernel⟩
private def rule25 : CheckedRules possible :=
  ⟨⟨25, 9527906273865506353653448278070374957056, 54476799, 565153238089728⟩, by decide +kernel⟩
private def rule26 : CheckedRules possible :=
  ⟨⟨26, 10208471007707383280617091546367746113536, 125796351, 4227858432⟩, by decide +kernel⟩
private def rule27 : CheckedRules possible :=
  ⟨⟨27, 10548753374628321744098913180516431691776, 268435455, 3892314112⟩, by decide +kernel⟩
private def rule28 : CheckedRules possible :=
  ⟨⟨28, 10208471007707383280617091546402105851904, 394231807, 4026531840⟩, by decide +kernel⟩
private def rule29 : CheckedRules possible :=
  ⟨⟨29, 10548753374628321744098913180567971299328, 1073741823, 3758096384⟩, by decide +kernel⟩
private def rule30 : CheckedRules possible :=
  ⟨⟨30, 10548753374628321744098913180576561233920, 2147483647, 3221225472⟩, by decide +kernel⟩
private def rule31 : CheckedRules possible :=
  ⟨⟨31, 10548753374628321744098913180580856201216, 4294967295, 2147483648⟩, by decide +kernel⟩
private def rule32 : CheckedRules possible :=
  ⟨⟨32, 2147483648, 4295033111, 10548753374628321744098913180580856201216⟩, by decide +kernel⟩
private def rule33 : CheckedRules possible :=
  ⟨⟨33, 3221225472, 12885099327, 10208471007707383280617091829071083470848⟩, by decide +kernel⟩
private def rule34 : CheckedRules possible :=
  ⟨⟨34, 3758096384, 30065231743, 9527906273865506353653449126051538010112⟩, by decide +kernel⟩
private def rule35 : CheckedRules possible :=
  ⟨⟨35, 5444517870814244791871592059184034611200, 64425496575, 2722258935367507707854571378189231194112⟩, by decide +kernel⟩
private def rule36 : CheckedRules possible :=
  ⟨⟨36, 2722258935367507707854570812047714418688, 98785761151, 5444517870814244791871592907934265245696⟩, by decide +kernel⟩
private def rule37 : CheckedRules possible :=
  ⟨⟨37, 9527906273865506353653448277249969094656, 270587084799, 566111049351168⟩, by decide +kernel⟩
private def rule38 : CheckedRules possible :=
  ⟨⟨38, 10208471007707383280617091545409934852096, 545469202431, 824633720832⟩, by decide +kernel⟩
private def rule39 : CheckedRules possible :=
  ⟨⟨39, 10548753374628321744098913179489917730816, 1095233437695, 549755813888⟩, by decide +kernel⟩
private def rule40 : CheckedRules possible :=
  ⟨⟨40, 9527906273786276977122062961232842850304, 1198314166143, 79229376162451282815828885504⟩, by decide +kernel⟩
private def rule41 : CheckedRules possible :=
  ⟨⟨41, 9527906273865506353653448278074615398400, 3569172299775, 565148976676864⟩, by decide +kernel⟩
private def rule48 : CheckedRules possible :=
  ⟨⟨48, 9527906273786276977122062961232842883072, 282673290876799, 79229371440084796647648788480⟩, by decide +kernel⟩
private def rule49 : CheckedRules possible :=
  ⟨⟨49, 9527906273865506353653448278074615447552, 847994102431743, 562949953421312⟩, by decide +kernel⟩
private def rule64 : CheckedRules possible :=
  ⟨⟨64, 553656516608, 18446744078004584727, 10548753374628321744098912331762174525440⟩, by decide +kernel⟩
private def rule65 : CheckedRules possible :=
  ⟨⟨65, 828874162176, 55340232234013754175, 10208471007707383280617090980256696762368⟩, by decide +kernel⟩
private def rule66 : CheckedRules possible :=
  ⟨⟨66, 566115325444096, 129127208546032093055, 9527906273865506353653448277245741236224⟩, by decide +kernel⟩
private def rule68 : CheckedRules possible :=
  ⟨⟨68, 2722258935367507707854571378193507811328, 424275113794105448319, 5444517870814244791871592059180008079360⟩, by decide +kernel⟩
private def rule72 : CheckedRules possible :=
  ⟨⟨72, 9527906273786276977122063526828872040448, 5146641597763279067007, 79229376162450435092363870208⟩, by decide +kernel⟩
private def rule80 : CheckedRules possible :=
  ⟨⟨80, 9527906273786276977122063526828872099968, 1214072461493867430483839, 79229371440083952222718656512⟩, by decide +kernel⟩
private def rule128 : CheckedRules possible :=
  ⟨⟨128, 553656516608, 340282366920938463481821351509772796183, 10548753374549092367364612830384814555136⟩, by decide +kernel⟩
private def rule129 : CheckedRules possible :=
  ⟨⟨129, 828874162176, 1020847100762815390445464054529318388543, 10208471007628153903901238222953046343680⟩, by decide +kernel⟩
private def rule130 : CheckedRules possible :=
  ⟨⟨130, 79229376162451283782177652736, 2381976568446569244372749460568409573247, 9527906273786276976974489008089509920768⟩, by decide +kernel⟩
private def rule132 : CheckedRules possible :=
  ⟨⟨132, 2722258935446737084017022095860360019968, 7826494439181584660081891084724774311807, 5444517870735015415413993718908291383296⟩, by decide +kernel⟩

private def cut0 : Search possible :=
  .combination [(19, 1), (21, 1), (22, 1), (25, 1), (26, 1), (28, 1), (33, 1), (34, 1), (36, 1), (40, 1), (64, 2)] (by decide +kernel)
private def cut1 : Search possible :=
  .combination [(15, 2), (25, 1), (26, 1), (28, 1), (33, 1), (34, 1), (36, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut2 : Search possible :=
  .combination [(15, 2), (21, 1), (22, 1), (25, 1), (26, 1), (35, 2), (36, 1), (40, 1), (64, 2)] (by decide +kernel)
private def cut3 : Search possible :=
  .combination [(15, 2), (25, 1), (26, 1), (35, 2), (36, 2), (64, 2), (128, 2)] (by decide +kernel)
private def cut4 : Search possible :=
  .combination [(15, 2), (21, 1), (22, 1), (25, 1), (26, 1), (36, 1), (40, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut7 : Search possible :=
  .combination [(15, 2), (22, 2), (25, 1), (35, 2), (40, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut8 : Search possible :=
  .combination [(15, 2), (19, 1), (21, 1), (22, 1), (24, 1), (35, 1), (37, 1), (38, 1), (40, 1), (64, 2)] (by decide +kernel)
private def cut9 : Search possible :=
  .combination [(15, 3), (24, 2), (35, 1), (37, 1), (38, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut10 : Search possible :=
  .combination [(15, 2), (22, 2), (24, 1), (35, 1), (37, 1), (40, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut11 : Search possible :=
  .combination [(14, 1), (15, 1), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (41, 1), (64, 4)] (by decide +kernel)
private def cut12 : Search possible :=
  .combination [(15, 1), (19, 1), (21, 1), (24, 1), (25, 1), (34, 1), (35, 1), (36, 1), (37, 1), (40, 1), (64, 1), (65, 1)] (by decide +kernel)
private def cut13 : Search possible :=
  .combination [(14, 1), (15, 1), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (40, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut14 : Search possible :=
  .combination [(14, 1), (15, 1), (24, 1), (25, 1), (34, 1), (35, 1), (36, 1), (37, 1), (64, 1), (65, 1), (128, 2)] (by decide +kernel)
private def cut15 : Search possible :=
  .combination [(14, 1), (15, 2), (19, 1), (21, 1), (25, 1), (35, 1), (36, 1), (40, 1), (65, 1), (128, 2)] (by decide +kernel)
private def cut16 : Search possible :=
  .combination [(14, 2), (15, 1), (24, 1), (25, 1), (34, 1), (35, 1), (36, 1), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)
private def cut17 : Search possible :=
  .combination [(14, 1), (15, 3), (19, 1), (21, 1), (25, 1), (34, 1), (36, 1), (40, 1), (65, 1), (129, 1)] (by decide +kernel)
private def cut18 : Search possible :=
  .combination [(14, 1), (15, 2), (19, 1), (21, 1), (24, 1), (35, 1), (37, 1), (40, 1), (65, 1), (128, 2)] (by decide +kernel)
private def cut19 : Search possible :=
  .combination [(14, 1), (15, 1), (24, 2), (34, 1), (35, 1), (36, 1), (37, 1), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)
private def cut20 : Search possible :=
  .combination [(14, 1), (15, 1), (19, 1), (21, 1), (24, 1), (35, 1), (36, 1), (40, 1), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)
private def cut21 : Search possible :=
  .combination [(15, 2), (19, 1), (20, 1), (24, 1), (35, 1), (36, 1), (40, 1), (66, 2), (129, 2)] (by decide +kernel)
private def cut22 : Search possible :=
  .combination [(15, 2), (24, 3), (35, 1), (36, 2), (65, 1), (66, 1), (129, 1), (130, 1)] (by decide +kernel)
private def cut23 : Search possible :=
  .combination [(15, 1), (18, 1), (20, 1), (24, 1), (34, 1), (36, 1), (40, 1), (66, 1), (68, 1), (72, 1), (129, 2)] (by decide +kernel)
private def cut24 : Search possible :=
  .combination [(15, 1), (24, 2), (33, 1), (34, 1), (36, 1), (65, 1), (66, 1), (68, 1), (129, 1), (130, 1), (132, 1)] (by decide +kernel)
private def cut25 : Search possible :=
  .combination [(13, 1), (14, 1), (21, 1), (22, 1), (25, 1), (26, 1), (35, 1), (36, 1), (40, 1), (48, 1), (64, 2)] (by decide +kernel)
private def cut26 : Search possible :=
  .combination [(13, 1), (14, 1), (21, 1), (22, 1), (25, 1), (26, 1), (35, 2), (36, 1), (40, 1), (64, 1), (128, 1)] (by decide +kernel)
private def cut27 : Search possible :=
  .combination [(13, 2), (14, 1), (21, 1), (22, 1), (25, 1), (26, 1), (36, 1), (40, 1), (48, 1), (64, 1), (128, 1)] (by decide +kernel)
private def cut28 : Search possible :=
  .combination [(14, 1), (22, 1), (25, 1), (35, 1), (37, 1), (64, 1)] (by decide +kernel)
private def cut29 : Search possible :=
  .combination [(14, 1), (22, 1), (25, 6), (35, 2), (64, 1), (128, 1)] (by decide +kernel)
private def cut30 : Search possible :=
  .combination [(11, 1), (13, 1), (14, 1), (19, 1), (21, 1), (22, 1), (24, 1), (35, 1), (37, 1), (38, 1), (40, 1), (48, 1), (64, 3)] (by decide +kernel)
private def cut31 : Search possible :=
  .combination [(19, 3), (21, 1), (22, 1), (24, 1), (35, 1), (37, 1), (38, 1), (40, 1), (64, 1), (128, 1)] (by decide +kernel)
private def cut32 : Search possible :=
  .combination [(11, 1), (13, 1), (14, 1), (19, 1), (21, 1), (22, 1), (35, 1), (37, 1), (40, 1), (48, 1), (64, 1), (128, 1)] (by decide +kernel)
private def cut33 : Search possible :=
  .combination [(14, 3), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (41, 1), (48, 1), (64, 2)] (by decide +kernel)
private def cut34 : Search possible :=
  .combination [(14, 4), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (41, 1), (64, 1), (65, 1)] (by decide +kernel)
private def cut35 : Search possible :=
  .combination [(14, 2), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (41, 1), (64, 2), (128, 2)] (by decide +kernel)
private def cut36 : Search possible :=
  .combination [(14, 3), (25, 1), (35, 1), (37, 1), (48, 3), (65, 3)] (by decide +kernel)
private def cut37 : Search possible :=
  .combination [(14, 5), (25, 2), (35, 1), (37, 1), (48, 1), (64, 1), (128, 1)] (by decide +kernel)
private def cut38 : Search possible :=
  .combination [(14, 3), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (40, 1), (65, 1), (128, 2)] (by decide +kernel)
private def cut39 : Search possible :=
  .combination [(14, 1), (24, 1), (25, 2), (34, 1), (35, 1), (36, 1), (37, 1), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)
private def cut40 : Search possible :=
  .combination [(14, 4), (21, 1), (25, 1), (35, 1), (48, 2), (65, 2), (128, 1)] (by decide +kernel)
private def cut41 : Search possible :=
  .combination [(14, 4), (19, 1), (21, 1), (25, 1), (35, 1), (36, 1), (40, 1), (65, 1), (129, 1)] (by decide +kernel)
private def cut42 : Search possible :=
  .combination [(14, 5), (48, 3), (65, 2), (129, 2)] (by decide +kernel)
private def cut43 : Search possible :=
  .combination [(14, 3), (19, 1), (21, 1), (35, 1), (37, 1), (48, 2), (65, 2), (128, 1)] (by decide +kernel)
private def cut44 : Search possible :=
  .combination [(14, 4), (19, 1), (21, 1), (24, 1), (35, 1), (37, 1), (40, 1), (65, 1), (129, 1)] (by decide +kernel)
private def cut45 : Search possible :=
  .combination [(7, 1), (11, 1), (13, 1), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (41, 1), (49, 1), (64, 2)] (by decide +kernel)
private def cut46 : Search possible :=
  .combination [(6, 256724206290559), (7, 317293309300942), (10, 256717254057030), (11, 317293309300942), (12, 256717254057030), (13, 317293309300942), (18, 365496499800198), (19, 426057687670368), (20, 365496499800198), (21, 426057687670368), (24, 365496499800198), (25, 426057687670368), (34, 365496499800198), (35, 426057687670368), (36, 365496499800198), (37, 426057687670368), (40, 365496499800198), (41, 426057687670368), (48, 474264162078804), (64, 664364410620053), (65, 724761175221876)] (by decide +kernel)
private def cut47 : Search possible :=
  .combination [(6, 1), (7, 3), (10, 1), (11, 3), (12, 1), (13, 3), (18, 2), (19, 4), (20, 2), (21, 4), (24, 2), (25, 4), (34, 2), (35, 4), (36, 2), (37, 4), (40, 2), (41, 4), (48, 2), (64, 3), (128, 7)] (by decide +kernel)
private def cut48 : Search possible :=
  .combination [(6, 1), (7, 2), (10, 1), (11, 2), (12, 1), (13, 2), (18, 3), (19, 4), (20, 3), (21, 4), (24, 3), (25, 4), (34, 3), (35, 4), (36, 3), (37, 4), (40, 3), (41, 4), (64, 3), (65, 3), (128, 3)] (by decide +kernel)
private def cut49 : Search possible :=
  .combination [(11, 1), (13, 1), (19, 1), (21, 1), (25, 1), (35, 1), (37, 1), (40, 1), (48, 1), (65, 1), (128, 2)] (by decide +kernel)
private def cut50 : Search possible :=
  .combination [(10, 1), (11, 1), (12, 1), (13, 1), (18, 1), (19, 1), (20, 1), (21, 1), (24, 1), (25, 3), (34, 1), (35, 2), (36, 1), (37, 2), (40, 2), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)
private def cut51 : Search possible :=
  .combination [(13, 1), (21, 1), (25, 1), (34, 1), (35, 1), (36, 1), (40, 1), (48, 1), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)
private def cut52 : Search possible :=
  .combination [(13, 1), (19, 1), (21, 1), (24, 1), (35, 1), (37, 1), (40, 1), (48, 1), (64, 1), (65, 1), (128, 1), (129, 1)] (by decide +kernel)

/-- Decision tree generated from exact rational certificates. -/
private def searchTree : Search possible :=
  (.split rule0
    (.split rule1
      (.split rule2
        (.split rule4
          (.split rule8
            (.split rule3
              (.split rule5
                (.split rule9
                  (.split rule6
                    (.split rule16
                      (.split rule10
                        (.split rule17
                          (.split rule18
                            (.split rule12
                              (.split rule80
                                .small
                                (.split rule20
                                  (.split rule7
                                    (.split rule29
                                      (.split rule30
                                        (.split rule31
                                          .small
                                          .small)
                                        .small)
                                      (.split rule32
                                        (.split rule39
                                          .small
                                          (.split rule11
                                            (.split rule27
                                              (.split rule33
                                                (.split rule28
                                                  .small
                                                  .small)
                                                .small)
                                              (.split rule33
                                                (.split rule132
                                                  (.split rule13
                                                    (.split rule14
                                                      (.split rule15
                                                        (.split rule24
                                                          cut24
                                                          .small)
                                                        .small)
                                                      .small)
                                                    .small)
                                                  (.split rule19
                                                    (.split rule13
                                                      (.split rule130
                                                        (.split rule14
                                                          (.split rule15
                                                            (.split rule24
                                                              (.split rule35
                                                                (.split rule36
                                                                  cut22
                                                                  .small)
                                                                .small)
                                                              .small)
                                                            .small)
                                                          .small)
                                                        (.split rule21
                                                          (.split rule22
                                                            (.split rule34
                                                              (.split rule24
                                                                (.split rule23
                                                                  (.split rule25
                                                                    (.split rule26
                                                                      (.split rule28
                                                                        .small
                                                                        .small)
                                                                      .small)
                                                                    .small)
                                                                  (.split rule36
                                                                    (.split rule25
                                                                      (.split rule26
                                                                        (.split rule15
                                                                          (.split rule28
                                                                            (.split rule64
                                                                              (.split rule40
                                                                                cut0
                                                                                (.split rule128
                                                                                  cut1
                                                                                  .small))
                                                                              .small)
                                                                            (.split rule64
                                                                              (.split rule35
                                                                                (.split rule40
                                                                                  cut2
                                                                                  (.split rule128
                                                                                    cut3
                                                                                    .small))
                                                                                (.split rule40
                                                                                  (.split rule128
                                                                                    cut4
                                                                                    .small)
                                                                                  .small))
                                                                              .small))
                                                                          (.split rule28
                                                                            (.split rule40
                                                                              (.split rule64
                                                                                cut0
                                                                                .small)
                                                                              .small)
                                                                            (.split rule40
                                                                              (.split rule64
                                                                                (.split rule35
                                                                                  (.split rule48
                                                                                    cut25
                                                                                    (.split rule128
                                                                                      cut26
                                                                                      .small))
                                                                                  (.split rule48
                                                                                    (.split rule128
                                                                                      cut27
                                                                                      .small)
                                                                                    .small))
                                                                                .small)
                                                                              .small)))
                                                                        (.split rule15
                                                                          (.split rule35
                                                                            (.split rule64
                                                                              (.split rule37
                                                                                cut28
                                                                                (.split rule40
                                                                                  (.split rule128
                                                                                    cut7
                                                                                    .small)
                                                                                  .small))
                                                                              .small)
                                                                            .small)
                                                                          (.split rule35
                                                                            (.split rule40
                                                                              (.split rule64
                                                                                (.split rule37
                                                                                  cut28
                                                                                  (.split rule48
                                                                                    (.split rule128
                                                                                      cut29
                                                                                      .small)
                                                                                    .small))
                                                                                .small)
                                                                              .small)
                                                                            .small)))
                                                                      (.split rule35
                                                                        (.split rule15
                                                                          (.split rule37
                                                                            (.split rule64
                                                                              (.split rule38
                                                                                (.split rule40
                                                                                  cut8
                                                                                  (.split rule128
                                                                                    cut9
                                                                                    .small))
                                                                                (.split rule40
                                                                                  (.split rule128
                                                                                    cut10
                                                                                    .small)
                                                                                  .small))
                                                                              .small)
                                                                            .small)
                                                                          (.split rule37
                                                                            (.split rule40
                                                                              (.split rule64
                                                                                (.split rule38
                                                                                  (.split rule48
                                                                                    cut30
                                                                                    (.split rule128
                                                                                      cut31
                                                                                      .small))
                                                                                  (.split rule48
                                                                                    (.split rule128
                                                                                      cut32
                                                                                      .small)
                                                                                    .small))
                                                                                .small)
                                                                              .small)
                                                                            .small))
                                                                        .small))
                                                                    (.split rule25
                                                                      (.split rule26
                                                                        (.split rule28
                                                                          .small
                                                                          .small)
                                                                        .small)
                                                                      .small)))
                                                                (.split rule23
                                                                  .small
                                                                  .small))
                                                              .small)
                                                            (.split rule34
                                                              (.split rule24
                                                                (.split rule36
                                                                  (.split rule35
                                                                    (.split rule40
                                                                      (.split rule64
                                                                        (.split rule14
                                                                          (.split rule15
                                                                            (.split rule25
                                                                              (.split rule37
                                                                                (.split rule65
                                                                                  cut12
                                                                                  (.split rule41
                                                                                    cut11
                                                                                    (.split rule128
                                                                                      cut13
                                                                                      .small)))
                                                                                (.split rule65
                                                                                  (.split rule128
                                                                                    cut15
                                                                                    .small)
                                                                                  .small))
                                                                              (.split rule65
                                                                                (.split rule128
                                                                                  (.split rule37
                                                                                    cut18
                                                                                    (.split rule129
                                                                                      cut20
                                                                                      .small))
                                                                                  .small)
                                                                                .small))
                                                                            (.split rule25
                                                                              (.split rule37
                                                                                (.split rule65
                                                                                  (.split rule128
                                                                                    cut38
                                                                                    (.split rule41
                                                                                      cut34
                                                                                      (.split rule48
                                                                                        cut36
                                                                                        .small)))
                                                                                  (.split rule41
                                                                                    (.split rule48
                                                                                      cut33
                                                                                      (.split rule128
                                                                                        cut35
                                                                                        .small))
                                                                                    (.split rule48
                                                                                      (.split rule128
                                                                                        cut37
                                                                                        .small)
                                                                                      .small)))
                                                                                (.split rule65
                                                                                  (.split rule128
                                                                                    (.split rule48
                                                                                      cut40
                                                                                      (.split rule129
                                                                                        cut41
                                                                                        .small))
                                                                                    .small)
                                                                                  .small))
                                                                              (.split rule65
                                                                                (.split rule128
                                                                                  (.split rule37
                                                                                    (.split rule48
                                                                                      cut43
                                                                                      (.split rule129
                                                                                        cut44
                                                                                        .small))
                                                                                    (.split rule48
                                                                                      (.split rule129
                                                                                        cut42
                                                                                        .small)
                                                                                      .small))
                                                                                  .small)
                                                                                .small)))
                                                                          (.split rule25
                                                                            (.split rule37
                                                                              (.split rule41
                                                                                (.split rule48
                                                                                  (.split rule65
                                                                                    cut46
                                                                                    (.split rule49
                                                                                      cut45
                                                                                      (.split rule128
                                                                                        cut47
                                                                                        .small)))
                                                                                  (.split rule65
                                                                                    (.split rule128
                                                                                      cut48
                                                                                      .small)
                                                                                    .small))
                                                                                (.split rule65
                                                                                  (.split rule128
                                                                                    (.split rule48
                                                                                      cut49
                                                                                      (.split rule129
                                                                                        cut50
                                                                                        .small))
                                                                                    .small)
                                                                                  .small))
                                                                              (.split rule65
                                                                                (.split rule128
                                                                                  (.split rule48
                                                                                    (.split rule129
                                                                                      cut51
                                                                                      .small)
                                                                                    .small)
                                                                                  .small)
                                                                                .small))
                                                                            (.split rule65
                                                                              (.split rule128
                                                                                (.split rule37
                                                                                  (.split rule48
                                                                                    (.split rule129
                                                                                      cut52
                                                                                      .small)
                                                                                    .small)
                                                                                  .small)
                                                                                .small)
                                                                              .small)))
                                                                        (.split rule14
                                                                          (.split rule15
                                                                            .small
                                                                            .small)
                                                                          .small))
                                                                      (.split rule64
                                                                        (.split rule14
                                                                          (.split rule65
                                                                            (.split rule128
                                                                              (.split rule15
                                                                                (.split rule25
                                                                                  (.split rule37
                                                                                    cut14
                                                                                    (.split rule129
                                                                                      cut16
                                                                                      .small))
                                                                                  (.split rule37
                                                                                    (.split rule129
                                                                                      cut19
                                                                                      .small)
                                                                                    .small))
                                                                                (.split rule25
                                                                                  (.split rule37
                                                                                    (.split rule129
                                                                                      cut39
                                                                                      .small)
                                                                                    .small)
                                                                                  .small))
                                                                              .small)
                                                                            .small)
                                                                          .small)
                                                                        .small))
                                                                    (.split rule64
                                                                      (.split rule14
                                                                        (.split rule15
                                                                          (.split rule65
                                                                            (.split rule128
                                                                              (.split rule25
                                                                                (.split rule40
                                                                                  (.split rule129
                                                                                    cut17
                                                                                    .small)
                                                                                  .small)
                                                                                .small)
                                                                              .small)
                                                                            .small)
                                                                          (.split rule40
                                                                            (.split rule65
                                                                              (.split rule128
                                                                                (.split rule25
                                                                                  (.split rule48
                                                                                    (.split rule129
                                                                                      cut42
                                                                                      .small)
                                                                                    .small)
                                                                                  .small)
                                                                                .small)
                                                                              .small)
                                                                            .small))
                                                                        .small)
                                                                      .small))
                                                                  .small)
                                                                .small)
                                                              .small))
                                                          (.split rule34
                                                            (.split rule64
                                                              (.split rule24
                                                                (.split rule36
                                                                  (.split rule65
                                                                    (.split rule14
                                                                      (.split rule15
                                                                        (.split rule128
                                                                          (.split rule35
                                                                            (.split rule40
                                                                              (.split rule66
                                                                                (.split rule129
                                                                                  cut21
                                                                                  .small)
                                                                                .small)
                                                                              .small)
                                                                            .small)
                                                                          .small)
                                                                        (.split rule40
                                                                          (.split rule128
                                                                            (.split rule35
                                                                              (.split rule48
                                                                                (.split rule66
                                                                                  (.split rule129
                                                                                    cut42
                                                                                    .small)
                                                                                  .small)
                                                                                .small)
                                                                              .small)
                                                                            .small)
                                                                          .small))
                                                                      .small)
                                                                    .small)
                                                                  .small)
                                                                .small)
                                                              .small)
                                                            .small)))
                                                      .small)
                                                    (.split rule34
                                                      (.split rule64
                                                        (.split rule65
                                                          (.split rule36
                                                            (.split rule24
                                                              (.split rule40
                                                                (.split rule13
                                                                  (.split rule66
                                                                    (.split rule14
                                                                      (.split rule15
                                                                        (.split rule68
                                                                          (.split rule128
                                                                            (.split rule72
                                                                              (.split rule129
                                                                                cut23
                                                                                .small)
                                                                              .small)
                                                                            .small)
                                                                          .small)
                                                                        (.split rule68
                                                                          (.split rule128
                                                                            (.split rule48
                                                                              (.split rule72
                                                                                (.split rule129
                                                                                  cut42
                                                                                  .small)
                                                                                .small)
                                                                              .small)
                                                                            .small)
                                                                          .small))
                                                                      .small)
                                                                    .small)
                                                                  .small)
                                                                .small)
                                                              .small)
                                                            .small)
                                                          .small)
                                                        .small)
                                                      .small)))
                                                .small))
                                            .small))
                                        .small))
                                    .small)
                                  .small))
                              .small)
                            .small)
                          .small)
                        .small)
                      .small)
                    .small)
                  .small)
                .small)
              .small)
            .small)
          .small)
        .small)
      .small)
    .small)

-- split: 234, small: 179, combination: 56

private theorem certificate_checked : check searchTree possible [] = true := by
  decide +kernel

theorem solution (n : ℕ) (hn : n ≤ 8) (a : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun e => Real.sqrt 2 < ∑ i, a i * (if e i then (1 : ℝ) else -1))).card * 8 ≤ 2 ^ n := by
  change tailCount a * 8 ≤ 2 ^ n
  let m := 8 - n
  have hadd : n + m = 8 := Nat.add_sub_of_le hn
  let a' : Fin (n + m) → ℝ := Fin.addCases a (fun _ : Fin m => 0)
  have ha' : ∑ i, a' i ^ 2 = 1 := by
    rw [Fin.sum_univ_add]
    simpa [a'] using ha
  have haux (k : ℕ) (hk : k = 8) (b : Fin k → ℝ) (hb : ∑ i, b i ^ 2 = 1) :
      tailCount b ≤ 32 := by
    subst k
    exact count_eight possible searchTree certificate_checked possible_valid b hb
  have h8 := haux _ hadd a' ha'
  have hpad : tailCount a * 2 ^ m ≤ 32 := by
    rw [← padding n m a]
    exact h8
  have hmul : (tailCount a * 8) * 2 ^ m ≤ (2 ^ n) * 2 ^ m := by
    calc
      _ = (tailCount a * 2 ^ m) * 8 := by ac_rfl
      _ ≤ 32 * 8 := Nat.mul_le_mul_right 8 hpad
      _ = 2 ^ n * 2 ^ m := by
        rw [← pow_add, hadd]
        decide
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

#print axioms solution

