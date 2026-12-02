-- Prove2me | solution 1 for FixedWeightClassesCoveringDP.exact_weighted_coverage
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T07:37:24.117182+00:00
-- url     : https://prove2.me/submissions/7b3eb5d3-5e0a-4b9f-bd58-454ffcf6d01b

import Definitions.hex_ca.hex_e9.Def_Def_FixedWeightClassesCoveringDP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source module: Partial

namespace FixedWeightClassesCoveringDP

/-- The normalization condition rules out an instance with no classes. -/
theorem noInstanceWithZeroClasses : IsEmpty (Instance 0) := by
  refine ⟨?_⟩
  intro I
  have h := I.normalized
  simp at h

/-- `find?` over the bounded natural-number range returns exactly its first
feasible budget. This characterization is independent of DP correctness. -/
theorem minimumBudget_characterization {k : ℕ} (I : Instance k)
    (alpha beta : ℚ) (q : ℕ) :
    minimumBudget I alpha beta = some q ↔
      q ≤ I.coordinates ∧ DPFeasible I q alpha beta ∧
        ∀ q' < q, ¬ DPFeasible I q' alpha beta := by
  let p : ℕ → Bool := fun n => dpFeasibleBool I n alpha beta
  change (List.range (I.coordinates + 1)).find? p = some q ↔ _
  rw [List.find?_eq_some_iff_getElem]
  simp only [List.length_range, List.getElem_range]
  constructor
  · rintro ⟨hp, i, hi, hq, hprior⟩
    have hqi : q = i := hq.symm
    subst i
    refine ⟨by omega, ?_, ?_⟩
    · simpa [DPFeasible, p] using hp
    · intro q' hlt hfeasible
      have hp' : p q' = true := by
        simpa [DPFeasible, p] using hfeasible
      have hfalse := hprior q' (by omega)
      simp [hp'] at hfalse
  · rintro ⟨hq, hfeasible, hminimal⟩
    have hp : p q = true := by
      simpa [DPFeasible, p] using hfeasible
    refine ⟨hp, q, by omega, rfl, ?_⟩
    intro j hj
    have hnot : ¬ p j = true := by
      intro htrue
      apply hminimal j (by omega)
      simpa [DPFeasible, p] using htrue
    simp [hnot]

/-- Membership in the finite box is exactly coordinatewise boundedness. -/
theorem mem_box_iff {k : ℕ} (bound : Fin k → ℕ) (v : Fin k → ℕ) :
    v ∈ box bound ↔ ∀ j, v j ≤ bound j := by
  classical
  constructor
  · intro hv j
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
    have hfj := (Finset.mem_pi.mp hf) j (Finset.mem_univ j)
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hfj)
  · intro hv
    let f : ∀ j : Fin k, j ∈ Finset.univ → ℕ :=
      fun j _ => v j
    have hf : f ∈ Finset.univ.pi (fun j => Finset.range (bound j + 1)) := by
      apply Finset.mem_pi.mpr
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hv j))
    refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
    funext j
    rfl

/-- A transition adds at most one copy of each remaining seed per coordinate. -/
theorem dpStep_box_bound {k : ℕ} (weight : Fin k → ℚ)
    (remaining : Fin k → ℕ) (needed : ℚ) (states : Finset (Fin k → ℕ))
    (cap : Fin k → ℕ) (hstates : ∀ v ∈ states, v ∈ box cap) :
    ∀ v ∈ dpStep weight remaining needed states,
      v ∈ box (fun j => cap j + remaining j) := by
  classical
  intro v hv
  obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hv
  have hprod := (Finset.mem_filter.mp hpair).1
  obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hprod
  apply (mem_box_iff _ _).2
  intro j
  exact Nat.add_le_add
    ((mem_box_iff cap pair.1).mp (hstates pair.1 hleft) j)
    ((mem_box_iff remaining pair.2).mp hright j)

/-- Every state after processing `m` coordinates is bounded by `m` copies
of the class's remaining seed count. -/
theorem dpRunAndCost_state_bound {k : ℕ} (m : ℕ) (weight : Fin k → ℚ)
    (remaining : Fin k → ℕ) (needed : ℚ) :
    ∀ v ∈ (dpRunAndCost m weight remaining needed).1,
      v ∈ box (fun j => m * remaining j) := by
  induction m with
  | zero =>
    intro v hv
    simp only [dpRunAndCost, List.range_zero, List.foldl_nil, Prod.fst,
      Finset.mem_singleton] at hv
    subst v
    apply (mem_box_iff _ _).2
    intro j
    simp
  | succ m ih =>
    simp only [dpRunAndCost, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Prod.fst]
    intro v hv
    have hstep := dpStep_box_bound weight remaining needed
      (dpRunAndCost m weight remaining needed).1
      (fun j => m * remaining j) ih v hv
    have heq : (fun j => m * remaining j + remaining j) =
        (fun j => (m + 1) * remaining j) := by
      funext j
      simp [Nat.succ_mul]
    rw [heq] at hstep
    exact hstep

/-- The executable DP state set lies in its claimed coordinatewise box. -/
theorem dpStates_coordinate_bound {k : ℕ} (coordinates : ℕ)
    (weight : Fin k → ℚ) (remaining : Fin k → ℕ) (needed : ℚ)
    (v : Fin k → ℕ) (hv : v ∈ dpStates coordinates weight remaining needed) :
    ∀ j, v j ≤ coordinates * remaining j := by
  have hb := dpRunAndCost_state_bound coordinates weight remaining needed v hv
  intro j
  exact (mem_box_iff _ _).mp hb j

/-- The cardinality of `box` is bounded by the product of its coordinate
range sizes. -/
theorem box_card_bound {k : ℕ} (bound : Fin k → ℕ) :
    (box bound).card ≤ ∏ j : Fin k, (bound j + 1) := by
  classical
  unfold box
  calc
    ((Finset.univ.pi (fun j => Finset.range (bound j + 1))).image
        (fun f j => f j (Finset.mem_univ j))).card
        ≤ (Finset.univ.pi (fun j => Finset.range (bound j + 1))).card :=
      Finset.card_image_le
    _ = ∏ j : Fin k, (bound j + 1) := by simp

/-- State-set cardinality follows from the coordinate bound. -/
theorem dpStates_card_bound {k : ℕ} (coordinates : ℕ)
    (weight : Fin k → ℚ) (remaining : Fin k → ℕ) (needed : ℚ) :
    (dpStates coordinates weight remaining needed).card ≤
      ∏ j : Fin k, (coordinates * remaining j + 1) := by
  apply (Finset.card_le_card ?_).trans
    (box_card_bound (fun j => coordinates * remaining j))
  intro v hv
  exact (mem_box_iff _ _).2
    (dpStates_coordinate_bound coordinates weight remaining needed v hv)

/-- Recorded transition work is bounded by `m` times the full state/choice
universe at the final coordinate bound. -/
theorem dpRunAndCost_cost_bound {k : ℕ} (m : ℕ) (weight : Fin k → ℚ)
    (remaining : Fin k → ℕ) (needed : ℚ) :
    (dpRunAndCost m weight remaining needed).2 ≤
      m * (∏ j : Fin k, (m * remaining j + 1)) * (box remaining).card := by
  induction m with
  | zero =>
    simp [dpRunAndCost]
  | succ m ih =>
    simp only [dpRunAndCost, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hcard := dpStates_card_bound m weight remaining needed
    have hprod : (∏ j : Fin k, (m * remaining j + 1)) ≤
        ∏ j : Fin k, ((m + 1) * remaining j + 1) := by
      apply Finset.prod_le_prod'
      intro j hj
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right (remaining j) (Nat.le_succ m)) 1
    calc
      (dpRunAndCost m weight remaining needed).2 +
          (dpRunAndCost m weight remaining needed).1.card * (box remaining).card
          ≤ m * (∏ j : Fin k, (m * remaining j + 1)) * (box remaining).card +
            (∏ j : Fin k, (m * remaining j + 1)) * (box remaining).card := by
              exact Nat.add_le_add ih
                (Nat.mul_le_mul_right _ hcard)
      _ = (m + 1) *
          ((∏ j : Fin k, (m * remaining j + 1)) * (box remaining).card) := by
            simp [Nat.succ_mul, Nat.mul_assoc]
      _ ≤ (m + 1) *
          ((∏ j : Fin k, ((m + 1) * remaining j + 1)) * (box remaining).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprod)
      _ = (m + 1) * (∏ j : Fin k, ((m + 1) * remaining j + 1)) *
          (box remaining).card := by
            rw [Nat.mul_assoc]


/-- Enlarging coordinate bounds enlarges the finite box. -/
theorem box_card_mono {k : ℕ} {a b : Fin k → ℕ}
    (hab : ∀ j, a j ≤ b j) : (box a).card ≤ (box b).card := by
  apply Finset.card_le_card
  intro v hv
  apply (mem_box_iff _ _).2
  intro j
  exact (mem_box_iff _ _).mp hv j |>.trans (hab j)

/-- The actual outer enumeration and all state/choice inspections are within
the stated transition bound. -/
theorem decisionEnumerationCount_le_transitionBound {k : ℕ}
    (I : Instance k) (alpha beta : ℚ) :
    decisionEnumerationCount I alpha beta ≤ transitionBound I := by
  classical
  let M := I.coordinates
  let X := M + 1
  let B := (box I.seeds).card
  let S := stateBound I
  let eligible := (box I.seeds).filter
    (fun accepted => weightedCount I.weight accepted ≤ alpha)
  have hB : B ≤ ∏ j : Fin k, (I.seeds j + 1) := by
    exact box_card_bound I.seeds
  have hcount : eligible.card ≤ B := Finset.card_le_card (Finset.filter_subset _ _)
  have houter : B * X ≤ X * (∏ j : Fin k, (I.seeds j + 1)) := by
    calc
      B * X ≤ (∏ j : Fin k, (I.seeds j + 1)) * X :=
        Nat.mul_le_mul_right X hB
      _ = X * (∏ j : Fin k, (I.seeds j + 1)) := Nat.mul_comm _ _
  have hsum :
      (∑ accepted ∈ eligible, X *
        (dpRunAndCost M I.weight (fun j => I.seeds j - accepted j)
          (1 - weightedCount I.weight accepted - beta)).2) ≤
        eligible.card * (X * M * S * B) := by
    calc
      _ ≤ ∑ accepted ∈ eligible, X * M * S * B := by
        apply Finset.sum_le_sum
        intro accepted haccepted
        let remaining : Fin k → ℕ := fun j => I.seeds j - accepted j
        have hrem : ∀ j, remaining j ≤ I.seeds j := fun j => Nat.sub_le _ _
        have hrembox : (box remaining).card ≤ B := box_card_mono hrem
        have hremprod :
            (∏ j : Fin k, (M * remaining j + 1)) ≤ S := by
          apply Finset.prod_le_prod'
          intro j hj
          dsimp [S, stateBound, M]
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_left I.coordinates (hrem j)) 1
        have hrun := dpRunAndCost_cost_bound M I.weight remaining
          (1 - weightedCount I.weight accepted - beta)
        have hrun' :
            (dpRunAndCost M I.weight remaining
              (1 - weightedCount I.weight accepted - beta)).2 ≤ M * S * B := by
          calc
            _ ≤ M * (∏ j : Fin k, (M * remaining j + 1)) *
                (box remaining).card := hrun
            _ ≤ M * S * B :=
              (by
                simpa [Nat.mul_assoc] using
                  Nat.mul_le_mul_left M (Nat.mul_le_mul hremprod hrembox))
        simpa [remaining, Nat.mul_assoc] using Nat.mul_le_mul_left X hrun'
      _ = eligible.card * (X * M * S * B) := by simp [Nat.mul_assoc]
  have hcost :
      eligible.card * (X * M * S * B) ≤ X ^ 2 * B ^ 2 * S := by
    have hM : M ≤ X := by simp [X]
    have hfactor : M * S * B * B ≤ X * S * B * B := by
      simpa [Nat.mul_assoc] using
        Nat.mul_le_mul_right (S * B * B) hM
    calc
      eligible.card * (X * M * S * B) ≤ B * (X * M * S * B) :=
        Nat.mul_le_mul_right _ hcount
      _ = X * (M * S * B * B) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ X * (X * S * B * B) := Nat.mul_le_mul_left X hfactor
      _ = X ^ 2 * B ^ 2 * S := by
        simp [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hcost' : X ^ 2 * B ^ 2 * S ≤
      X ^ 2 * (∏ j : Fin k, (I.seeds j + 1)) ^ 2 * S := by
    have hBB := Nat.mul_le_mul hB hB
    exact Nat.mul_le_mul_right S
      (Nat.mul_le_mul_left (X ^ 2) (by simpa [pow_two] using hBB))
  unfold decisionEnumerationCount transitionBound
  calc
    (box I.seeds).card * (I.coordinates + 1) +
        (∑ accepted ∈ (box I.seeds).filter
          (fun accepted => weightedCount I.weight accepted ≤ alpha),
          (I.coordinates + 1) *
            (dpRunAndCost I.coordinates I.weight
              (fun j => I.seeds j - accepted j)
              (1 - weightedCount I.weight accepted - beta)).2)
        =
        (∑ accepted ∈ eligible, X *
          (dpRunAndCost M I.weight (fun j => I.seeds j - accepted j)
            (1 - weightedCount I.weight accepted - beta)).2) +
          (box I.seeds).card * (I.coordinates + 1) := by
            simp [M, X, eligible, Nat.add_comm]
    _ ≤ X ^ 2 * (∏ j : Fin k, (I.seeds j + 1)) ^ 2 *
          (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) +
        X * (∏ j : Fin k, (I.seeds j + 1)) :=
          Nat.add_le_add
            (calc
              _ ≤ eligible.card * (X * M * S * B) := hsum
              _ ≤ X ^ 2 * B ^ 2 * S := hcost
              _ ≤ X ^ 2 * (∏ j : Fin k, (I.seeds j + 1)) ^ 2 * S := hcost'
              _ = X ^ 2 * (∏ j : Fin k, (I.seeds j + 1)) ^ 2 *
                  (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) := by
                    simp [M, S, stateBound])
            (by simpa [M, X] using houter)
    _ = (I.coordinates + 1) ^ 2 *
          (∏ j : Fin k, (I.seeds j + 1)) ^ 2 *
          (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) +
        (I.coordinates + 1) * (∏ j : Fin k, (I.seeds j + 1)) := by
          simp [X, M]

/-- For fixed `k`, the explicit enumeration bound is polynomial in the
binary input length. -/
theorem fixedClassPolynomialTransitionBound_proof :
    FixedClassPolynomialTransitionBound := by
  intro k I alpha beta
  let L := binaryInputLength I alpha beta
  let b := L + 1
  have hkpos : 1 ≤ k := by
    cases k with
    | zero => exact False.elim (noInstanceWithZeroClasses.false I)
    | succ k => omega
  have hM : I.coordinates ≤ L := by
    dsimp [L, binaryInputLength]
    omega
  have hseed_sum (j : Fin k) :
      I.seeds j ≤ explicitSeedCount I := by
    unfold explicitSeedCount
    exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ j)
  have hseed (j : Fin k) : I.seeds j ≤ L := by
    have hs := hseed_sum j
    dsimp [L, binaryInputLength]
    omega
  have hX : I.coordinates + 1 ≤ b := by
    dsimp [b]
    exact Nat.add_le_add_right hM 1
  have hbase2 : 2 ≤ b := by
    dsimp [b, L, binaryInputLength]
    omega
  have hbase : 0 < b := by omega
  have hseedprod :
      (∏ j : Fin k, (I.seeds j + 1)) ≤ b ^ k := by
    calc
      (∏ j : Fin k, (I.seeds j + 1)) ≤ ∏ _ : Fin k, b := by
        apply Finset.prod_le_prod'
        intro j hj
        dsimp [b]
        exact Nat.add_le_add_right (hseed j) 1
      _ = b ^ k := by simp
  have hstateprod :
      (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) ≤
        b ^ (2 * k) := by
    calc
      (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) ≤
          ∏ _ : Fin k, b ^ 2 := by
        apply Finset.prod_le_prod'
        intro j hj
        have hmul := Nat.mul_le_mul (hM) (hseed j)
        have hstep : I.coordinates * I.seeds j + 1 ≤ L * L + 1 :=
          Nat.add_le_add_right hmul 1
        have hL : L * L + 1 ≤ (L + 1) * (L + 1) := by
          calc
            L * L + 1 ≤ L * L + (L + 1) :=
              Nat.add_le_add_left (by omega) _
            _ ≤ L * L + (L + L + 1) :=
              Nat.add_le_add_left (by omega) _
            _ = (L + 1) * (L + 1) := by
              simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc,
                Nat.add_comm, Nat.add_left_comm, Nat.mul_comm]
        exact hstep.trans (by simpa [b, pow_two] using hL)
      _ = (b ^ 2) ^ k := by simp
      _ = b ^ (2 * k) := by
        rw [← Nat.pow_mul b 2 k]
  have hterm1 :
      (I.coordinates + 1) ^ 2 *
        (∏ j : Fin k, (I.seeds j + 1)) ^ 2 *
        (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) ≤
        b ^ (4 * k + 2) := by
    have hX2 : (I.coordinates + 1) ^ 2 ≤ b ^ 2 :=
      Nat.pow_le_pow_left hX 2
    have hP2 :
        (∏ j : Fin k, (I.seeds j + 1)) ^ 2 ≤ (b ^ k) ^ 2 :=
      Nat.pow_le_pow_left hseedprod 2
    calc
      _ ≤ b ^ 2 * (b ^ k) ^ 2 * b ^ (2 * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul hX2 hP2) hstateprod
      _ = b ^ (4 * k + 2) := by
        rw [← Nat.pow_mul b k 2, ← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
  have hterm2 :
      (I.coordinates + 1) * (∏ j : Fin k, (I.seeds j + 1)) ≤
        b ^ (4 * k + 2) := by
    calc
      _ ≤ b * b ^ k := Nat.mul_le_mul hX hseedprod
      _ = b ^ (k + 1) := by simp [pow_succ, Nat.mul_comm]
      _ ≤ b ^ (4 * k + 2) :=
        Nat.pow_le_pow_right hbase (by omega)
  have hsum :
      b ^ (4 * k + 2) + b ^ (4 * k + 2) ≤ b ^ (4 * k + 3) := by
    calc
      b ^ (4 * k + 2) + b ^ (4 * k + 2) =
          b ^ (4 * k + 2) * 2 := by omega
      _ ≤ b ^ (4 * k + 2) * b := Nat.mul_le_mul_left _ hbase2
      _ = b ^ (4 * k + 3) := by rw [← pow_succ]
  refine ⟨decisionEnumerationCount_le_transitionBound I alpha beta, ?_⟩
  unfold transitionBound
  calc
    (I.coordinates + 1) ^ 2 *
        (∏ j : Fin k, (I.seeds j + 1)) ^ 2 *
        (∏ j : Fin k, (I.coordinates * I.seeds j + 1)) +
      (I.coordinates + 1) * (∏ j : Fin k, (I.seeds j + 1))
        ≤ b ^ (4 * k + 2) + b ^ (4 * k + 2) :=
          Nat.add_le_add hterm1 hterm2
    _ ≤ (binaryInputLength I alpha beta + 1) ^ (4 * k + 3) := by
          simpa [b, L] using hsum

/-- Coordinatewise sum of a sequence of cumulative coverage vectors. -/
def sumVectors {k : ℕ} (xs : List (Fin k → ℕ)) : Fin k → ℕ :=
  xs.foldl (fun acc v => acc + v) 0

/-- Every final DP state expands to one admissible coverage vector per
coordinate, with the state equal to their cumulative sum. -/
theorem dpStates_has_coverage_sequence {k : ℕ} (m : ℕ)
    (weight : Fin k → ℚ) (remaining : Fin k → ℕ) (needed : ℚ)
    (v : Fin k → ℕ) (hv : v ∈ dpStates m weight remaining needed) :
    ∃ xs : List (Fin k → ℕ), xs.length = m ∧
      (∀ x ∈ xs, x ∈ box remaining ∧
        needed ≤ weightedCount weight x) ∧ sumVectors xs = v := by
  revert v
  induction m with
  | zero =>
    intro v hv
    simp only [dpStates, dpRunAndCost, List.range_zero, List.foldl_nil,
      Finset.mem_singleton] at hv
    subst v
    refine ⟨[], by simp, ?_, ?_⟩
    · intro x hx
      simp at hx
    · rfl
  | succ m ih =>
    intro v hv
    simp only [dpStates, dpRunAndCost, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Prod.fst] at hv
    obtain ⟨pair, hpair, hv⟩ := Finset.mem_image.mp hv
    have hfilter := Finset.mem_filter.mp hpair
    obtain ⟨hprev, hchoice⟩ := Finset.mem_product.mp hfilter.1
    obtain ⟨xs, hlen, hproperty, hsum⟩ := ih pair.1 hprev
    refine ⟨xs ++ [pair.2], ?_, ?_, ?_⟩
    · simp [hlen]
    · intro x hx
      rcases List.mem_append.mp hx with hleft | hright
      · exact hproperty x hleft
      · simp only [List.mem_singleton] at hright
        subst x
        exact ⟨hchoice, hfilter.2⟩
    · have happend : sumVectors (xs ++ [pair.2]) =
          sumVectors xs + pair.2 := by
        funext j
        simp [sumVectors, List.foldl_append]
      rw [happend, hsum, hv]

/-- With a full budget of `m` checks, the column-cap and total-degree
conditions force every coordinate to occur in every seed row. -/
theorem fullBudget_column_counts {n m : ℕ} (counts : Fin m → ℕ)
    (hcap : ∀ i, counts i ≤ n)
    (hsum : (∑ i : Fin m, counts i) = m * n) :
    ∀ i, counts i = n := by
  intro i
  by_contra hne
  have hlt : counts i < n := by
    have hi := hcap i
    omega
  have hstrict :
      (∑ j : Fin m, counts j) < ∑ _ : Fin m, n :=
    Finset.sum_lt_sum
      (fun j hj => hcap j)
      ⟨i, Finset.mem_univ i, hlt⟩
  have hconst : (∑ _ : Fin m, n) = m * n := by simp
  rw [hsum, hconst] at hstrict
  omega

/-- At full budget every seed checks every coordinate. -/
theorem fullBudget_matrix_exists {n m : ℕ} (counts : Fin m → ℕ)
    (hcap : ∀ i, counts i ≤ n)
    (hsum : (∑ i : Fin m, counts i) = m * n) :
    ∃ checks : Fin n → Finset (Fin m),
      (∀ s, (checks s).card = m) ∧
      (∀ i, (Finset.univ.filter fun s => i ∈ checks s).card = counts i) := by
  refine ⟨fun _ => Finset.univ, ?_, ?_⟩
  · intro s
    simp
  · intro i
    rw [fullBudget_column_counts counts hcap hsum i]
    simp






end FixedWeightClassesCoveringDP

-- Source module: CyclicCounts

namespace FixedWeightClassesCoveringDP
open scoped BigOperators


/-- In q complete residue cycles, each residue below n appears q times. -/
theorem cycle_residue_count (n q s : ℕ) (hs : s < n) :
    ((Finset.range (q * n)).filter fun t => t % n = s).card = q := by
  let p : ℕ → Prop := fun t => t % n = s
  have hn : 0 < n := by omega
  have hone : Nat.count p n = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : (Finset.range n).filter p = {s} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, p]
      constructor
      · rintro ⟨ht, he⟩
        simpa [Nat.mod_eq_of_lt ht] using he
      · intro he
        subst t
        exact ⟨hs, Nat.mod_eq_of_lt hs⟩
    rw [hfilter]
    simp
  have hcount : Nat.count p (q * n) = q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.count_add]
      have hperiod : (fun k => p (q * n + k)) = p := by
        funext k
        simp [p, Nat.add_mod, Nat.mod_eq_of_lt (Nat.mod_lt k hn)]
      simpa only [hperiod, ih, hone]
  simpa [Nat.count_eq_card_filter_range, p] using hcount

/-- A segment no longer than one cycle has no repeated residue. -/
theorem cycle_chunk_injective (n start length : ℕ) (hlen : length ≤ n) :
    Set.InjOn (fun t => (start + t) % n) (Finset.range length) := by
  intro a ha b hb h
  have ha' : a < n := lt_of_lt_of_le (Finset.mem_range.mp ha) hlen
  have hb' : b < n := lt_of_lt_of_le (Finset.mem_range.mp hb) hlen
  have hmod : Nat.ModEq n (start + a) (start + b) := h
  have hcancel := hmod.add_left_cancel' start
  dsimp [Nat.ModEq] at hcancel
  simpa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hcancel

/-- A segment of length at most n contains exactly that many distinct residues. -/
theorem cycle_chunk_card (n start length : ℕ) (hlen : length ≤ n) :
    ((Finset.range length).image fun t => (start + t) % n).card = length := by
  rw [Finset.card_image_of_injOn (cycle_chunk_injective n start length hlen),
    Finset.card_range]

/-- A short segment contains a given residue either once or not at all. -/
theorem cycle_chunk_residue_count (n start length r : ℕ) (hlen : length ≤ n) :
    Nat.count (fun t => (start + t) % n = r) length =
      if r ∈ (Finset.range length).image (fun t => (start + t) % n) then 1 else 0 := by
  rw [Nat.count_eq_card_filter_range]
  by_cases hr : r ∈ (Finset.range length).image (fun t => (start + t) % n)
  · obtain ⟨t, ht, htr⟩ := Finset.mem_image.mp hr
    have hsingle :
        (Finset.range length).filter (fun u => (start + u) % n = r) = {t} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hur⟩
        exact cycle_chunk_injective n start length hlen hu ht (hur.trans htr.symm)
      · intro hu
        subst u
        exact ⟨ht, htr⟩
    simp [hr, hsingle]
  · have hempty :
        (Finset.range length).filter (fun u => (start + u) % n = r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have h := Finset.mem_filter.mp ht
      exact hr (Finset.mem_image.mpr ⟨t, h.1, h.2⟩)
    simp [hr, hempty]

/-- Number of slots before column j. -/
def cyclePrefix (counts : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, counts i

/-- Residues assigned to one column in the cyclic construction. -/
def cycleChunk (n : ℕ) (counts : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range (counts j)).image (fun t => (cyclePrefix counts j + t) % n)

/-- Summing columns that contain a residue counts its slots in the prefix. -/
theorem cycle_prefix_residue_count (n m r : ℕ) (counts : ℕ → ℕ)
    (hcap : ∀ j < m, counts j ≤ n) :
    (∑ j ∈ Finset.range m, if r ∈ cycleChunk n counts j then 1 else 0) =
      Nat.count (fun t => t % n = r) (cyclePrefix counts m) := by
  induction m with
  | zero => simp [cyclePrefix]
  | succ m ih =>
    have hm : ∀ j < m, counts j ≤ n := by
      intro j hj
      exact hcap j (by omega)
    have hlast : counts m ≤ n := hcap m (by omega)
    simp only [Finset.sum_range_succ]
    rw [ih hm]
    have hpref : cyclePrefix counts (m + 1) = cyclePrefix counts m + counts m := by
      simp [cyclePrefix, Finset.sum_range_succ]
    rw [hpref, Nat.count_add]
    rw [cycle_chunk_residue_count n (cyclePrefix counts m) (counts m) r hlast]
    rfl

/-- Cyclically pack the requested column degrees into n rows. Each column has
the requested size and every row occurs in exactly q columns. -/
theorem cyclic_column_matrix (n m q : ℕ) (counts : ℕ → ℕ)
    (hcap : ∀ j < m, counts j ≤ n)
    (hsum : cyclePrefix counts m = q * n) :
    ∃ columns : Fin m → Finset ℕ,
      (∀ j r, r ∈ columns j → r < n) ∧
      (∀ j, (columns j).card = counts j.val) ∧
      (∀ r < n, (∑ j : Fin m, if r ∈ columns j then 1 else 0) = q) := by
  refine ⟨fun j => cycleChunk n counts j.val, ?_, ?_, ?_⟩
  · intro j r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    have ht' := Finset.mem_range.mp ht
    have hc := hcap j.val j.isLt
    have hn : 0 < n := by omega
    exact Nat.mod_lt _ hn
  · intro j
    exact cycle_chunk_card n (cyclePrefix counts j.val) (counts j.val)
      (hcap j.val j.isLt)
  · intro r hr
    have hp := cycle_prefix_residue_count n m r counts hcap
    rw [hsum] at hp
    have hcount : Nat.count (fun t => t % n = r) (q * n) = q := by
      simpa [Nat.count_eq_card_filter_range] using cycle_residue_count n q r hr
    have hresult := hp.trans hcount
    rw [Fin.sum_univ_eq_sum_range (fun j => if r ∈ cycleChunk n counts j then 1 else 0) m]
    exact hresult

/-- Realize any capped column degrees with equal row degree. -/
theorem cyclic_matrix_exists {n m q : ℕ} (counts : Fin m → ℕ)
    (hcap : ∀ j, counts j ≤ n)
    (hsum : (∑ j : Fin m, counts j) = q * n) :
    ∃ checks : Fin n → Finset (Fin m),
      (∀ s, (checks s).card = q) ∧
      (∀ j, (Finset.univ.filter fun s => j ∈ checks s).card = counts j) := by
  let counts' : ℕ → ℕ := fun j => if h : j < m then counts ⟨j, h⟩ else 0
  have hcap' : ∀ j < m, counts' j ≤ n := by
    intro j hj
    simpa [counts', hj] using hcap ⟨j, hj⟩
  have hsum' : cyclePrefix counts' m = q * n := by
    unfold cyclePrefix
    rw [← Finset.sum_fin_eq_sum_range counts]
    exact hsum
  obtain ⟨columns, hbounded, hcard, hrows⟩ :=
    cyclic_column_matrix n m q counts' hcap' hsum'
  let checks : Fin n → Finset (Fin m) :=
    fun s => Finset.univ.filter fun j => s.val ∈ columns j
  refine ⟨checks, ?_, ?_⟩
  · intro s
    rw [show checks s = Finset.univ.filter (fun j => s.val ∈ columns j) from rfl]
    rw [Finset.card_filter]
    exact hrows s.val s.isLt
  · intro j
    let active : Finset (Fin n) := Finset.univ.filter fun s => j ∈ checks s
    have himage : active.image Fin.val = columns j := by
      ext r
      constructor
      · intro hr
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
        simpa [active, checks] using hs
      · intro hr
        let s : Fin n := ⟨r, hbounded j r hr⟩
        refine Finset.mem_image.mpr ⟨s, ?_, rfl⟩
        simpa [active, checks, s] using hr
    have hsize : (active.image Fin.val).card = active.card :=
      Finset.card_image_of_injective active Fin.val_injective
    calc
      (Finset.univ.filter fun s => j ∈ checks s).card = active.card := rfl
      _ = (active.image Fin.val).card := hsize.symm
      _ = (columns j).card := congrArg Finset.card himage
      _ = counts j := by simpa [counts'] using hcard j

end FixedWeightClassesCoveringDP

-- Source module: CyclicFiniteSet

namespace FixedWeightClassesCoveringDP
open scoped BigOperators

/-- Assign the requested column degrees to precisely the selected rows, with
exactly q columns assigned to each selected row. -/
theorem cyclic_matrix_on_subset {n m q : ℕ} (rows : Finset (Fin n))
    (counts : Fin m → ℕ) (hcap : ∀ j, counts j ≤ rows.card)
    (hsum : (∑ j : Fin m, counts j) = q * rows.card) :
    ∃ checks : Fin n → Finset (Fin m),
      (∀ s ∈ rows, (checks s).card = q) ∧
      (∀ s ∉ rows, checks s = ∅) ∧
      (∀ j, (rows.filter fun s => j ∈ checks s).card = counts j) := by
  obtain ⟨base, hbase, hcounts⟩ := cyclic_matrix_exists counts hcap hsum
  let e : Fin rows.card ≃ {s : Fin n // s ∈ rows} := (rows.orderIsoOfFin rfl).toEquiv
  let checks : Fin n → Finset (Fin m) := fun s =>
    if h : s ∈ rows then base (e.symm ⟨s, h⟩) else ∅
  refine ⟨checks, ?_, ?_, ?_⟩
  · intro s hs
    simpa [checks, hs] using hbase (e.symm ⟨s, hs⟩)
  · intro s hs
    simp [checks, hs]
  · intro j
    let active : Finset (Fin rows.card) := Finset.univ.filter fun i => j ∈ base i
    let toRow : Fin rows.card → Fin n := fun i => (e i).val
    have htoRow : Function.Injective toRow := by
      intro a b hab
      apply e.injective
      exact Subtype.ext hab
    have himage : active.image toRow = rows.filter (fun s => j ∈ checks s) := by
      ext s
      constructor
      · intro hs
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
        have hi' : j ∈ base i := by simpa [active] using hi
        have hrow : toRow i ∈ rows := (e i).property
        apply Finset.mem_filter.mpr
        refine ⟨hrow, ?_⟩
        simpa [checks, hrow, toRow] using hi'
      · intro hs
        obtain ⟨hrow, hj⟩ := Finset.mem_filter.mp hs
        let i : Fin rows.card := e.symm ⟨s, hrow⟩
        have hi : j ∈ base i := by simpa [checks, hrow, i] using hj
        refine Finset.mem_image.mpr ⟨i, ?_, ?_⟩
        · simpa [active] using hi
        · simp [toRow, i]
    calc
      (rows.filter fun s => j ∈ checks s).card = (active.image toRow).card := by rw [himage]
      _ = active.card := Finset.card_image_of_injective active htoRow
      _ = counts j := hcounts j

end FixedWeightClassesCoveringDP

-- Source module: VectorSums

namespace FixedWeightClassesCoveringDP
open scoped BigOperators

/-- Evaluate a coordinate after summing a list of class vectors. -/
theorem sumVectors_apply_eq_list_sum {k : ℕ} (xs : List (Fin k → ℕ)) (j : Fin k) :
    sumVectors xs j = (xs.map fun x => x j).sum := by
  have hfold : ∀ (ys : List (Fin k → ℕ)) (acc : Fin k → ℕ),
      (ys.foldl (fun a v => a + v) acc) j = acc j + (ys.map fun x => x j).sum := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons x ys ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp [Nat.add_assoc]
  simpa [sumVectors] using hfold xs 0

/-- The same sum expressed over the finite list-index type. -/
theorem sumVectors_apply_eq_index_sum {k : ℕ} (xs : List (Fin k → ℕ)) (j : Fin k) :
    sumVectors xs j = ∑ i : Fin xs.length, (xs.get i) j := by
  rw [sumVectors_apply_eq_list_sum]
  simpa using (Fin.sum_univ_fun_getElem xs (fun x => x j)).symm

/-- Double-count incidences by column or by selected row. -/
theorem incidence_sum_by_columns {n m : ℕ} (rows : Finset (Fin n))
    (checks : Fin n → Finset (Fin m)) :
    (∑ j : Fin m, (rows.filter fun s => j ∈ checks s).card) =
      ∑ s ∈ rows, (checks s).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  symm
  simpa using (Finset.card_filter (fun j : Fin m => j ∈ checks s) Finset.univ)

end FixedWeightClassesCoveringDP

-- Source module: PlanAssembly

namespace FixedWeightClassesCoveringDP
open scoped BigOperators

/-- Every bounded accepted-count vector is realized by actual finite seed sets. -/
theorem accepted_sets_exist {k : ℕ} (I : Instance k) (accepted : Fin k → ℕ)
    (hcap : ∀ j, accepted j ≤ I.seeds j) :
    ∃ sets : ∀ j : Fin k, Finset (Fin (I.seeds j)),
      ∀ j, (sets j).card = accepted j := by
  classical
  have hsets : ∀ j : Fin k, ∃ s : Finset (Fin (I.seeds j)), s.card = accepted j := by
    intro j
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (I.seeds j))))
      (n := accepted j) (by simpa using hcap j)
    exact ⟨s, hs⟩
  choose sets hsets using hsets
  exact ⟨sets, hsets⟩

/-- Realize admissible class/coordinate coverage counts by an actual seed plan. -/
theorem exists_seedPlan_with_coverage {k : ℕ} (I : Instance k) (q : ℕ)
    (accepted : Fin k → ℕ) (coverage : Fin I.coordinates → Fin k → ℕ)
    (haccepted : ∀ j, accepted j ≤ I.seeds j)
    (hcap : ∀ i j, coverage i j ≤ I.seeds j - accepted j)
    (hsum : ∀ j, (∑ i : Fin I.coordinates, coverage i j) =
      effectiveBudget I q * (I.seeds j - accepted j)) :
    ∃ plan : SeedPlan I (effectiveBudget I q),
      (∀ j, (plan.acceptsZero j).card = accepted j) ∧
      (∀ i j, (Finset.univ.filter fun s : Fin (I.seeds j) =>
        s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s).card = coverage i j) := by
  classical
  obtain ⟨sets, hsets⟩ := accepted_sets_exist I accepted haccepted
  have hremaining : ∀ j, (Finset.univ \ sets j).card = I.seeds j - accepted j := by
    intro j
    simp [Finset.card_sdiff, hsets]
  have hexists : ∀ j : Fin k, ∃ checks : Fin (I.seeds j) → Finset (Fin I.coordinates),
      (∀ s ∈ Finset.univ \ sets j, (checks s).card = effectiveBudget I q) ∧
      (∀ s ∉ Finset.univ \ sets j, checks s = ∅) ∧
      (∀ i, ((Finset.univ \ sets j).filter fun s => i ∈ checks s).card = coverage i j) := by
    intro j
    apply cyclic_matrix_on_subset (Finset.univ \ sets j) (fun i => coverage i j)
    · intro i
      simpa [hremaining j] using hcap i j
    · simpa [hremaining j] using hsum j
  choose checks hrow hnot hcolumn using hexists
  let plan : SeedPlan I (effectiveBudget I q) := {
    acceptsZero := sets
    checks := checks
    checks_size := by
      intro j s hs
      apply hrow j s
      simp [hs] }
  refine ⟨plan, ?_, ?_⟩
  · intro j
    exact hsets j
  · intro i j
    have hf : (Finset.univ.filter fun s : Fin (I.seeds j) =>
        s ∉ sets j ∧ i ∈ checks j s) =
        (Finset.univ \ sets j).filter (fun s => i ∈ checks j s) := by
      ext s
      simp
    change (Finset.univ.filter fun s : Fin (I.seeds j) =>
      s ∉ sets j ∧ i ∈ checks j s).card = coverage i j
    rw [hf]
    exact hcolumn j i

end FixedWeightClassesCoveringDP

-- Source module: DPToPlans


set_option autoImplicit false

namespace FixedWeightClassesCoveringDP

/-- Unpack the accepted-count vector and terminal cumulative-coverage state
from a successful executable DP decision. -/
theorem dpFeasible_witness {k : ℕ} (I : Instance k) (q : ℕ)
    (alpha beta : ℚ) (h : DPFeasible I q alpha beta) :
    ∃ accepted : Fin k → ℕ,
      accepted ∈ box I.seeds ∧
      weightedCount I.weight accepted ≤ alpha ∧
      (fun j => effectiveBudget I q * (I.seeds j - accepted j)) ∈
        dpStates I.coordinates I.weight
          (fun j => I.seeds j - accepted j)
          (1 - weightedCount I.weight accepted - beta) := by
  classical
  unfold DPFeasible dpFeasibleBool at h
  simp only [decide_eq_true_eq] at h
  have hne : ((box I.seeds).filter
      (fun accepted => weightedCount I.weight accepted ≤ alpha ∧
        (fun j => effectiveBudget I q * (I.seeds j - accepted j)) ∈
          dpStates I.coordinates I.weight
            (fun j => I.seeds j - accepted j)
            (1 - weightedCount I.weight accepted - beta))).Nonempty := by
    simpa using h
  obtain ⟨accepted, ha⟩ := hne
  have ha' := Finset.mem_filter.mp ha
  exact ⟨accepted, ha'.1, ha'.2.1, ha'.2.2⟩

/-- A terminal DP state has a coordinate-wise admissible coverage vector for
 each coordinate, whose cumulative sum is the terminal vector. -/
theorem dpFeasible_coverage_sequence {k : ℕ} (I : Instance k) (q : ℕ)
    (alpha beta : ℚ) (accepted : Fin k → ℕ)
    (hstate : (fun j => effectiveBudget I q * (I.seeds j - accepted j)) ∈
      dpStates I.coordinates I.weight (fun j => I.seeds j - accepted j)
        (1 - weightedCount I.weight accepted - beta)) :
    ∃ xs : List (Fin k → ℕ), xs.length = I.coordinates ∧
      (∀ x ∈ xs,
        x ∈ box (fun j => I.seeds j - accepted j) ∧
        1 - weightedCount I.weight accepted - beta ≤ weightedCount I.weight x) ∧
      sumVectors xs =
        (fun j => effectiveBudget I q * (I.seeds j - accepted j)) := by
  exact dpStates_has_coverage_sequence I.coordinates I.weight
    (fun j => I.seeds j - accepted j)
    (1 - weightedCount I.weight accepted - beta)
    (fun j => effectiveBudget I q * (I.seeds j - accepted j)) hstate

/-- Taking one class coordinate of the cumulative list sum is the sum of
that coordinate over the list. -/
theorem sumVectors_apply {k : ℕ} (xs : List (Fin k → ℕ)) (j : Fin k) :
    sumVectors xs j = (xs.map fun x => x j).sum := by
  exact sumVectors_apply_eq_list_sum xs j

/-- The DP terminal equality gives exact total column degree for each class. -/
theorem dpCoverage_column_sum {k : ℕ} (I : Instance k) (q : ℕ)
    (remaining : Fin k → ℕ) (xs : List (Fin k → ℕ))
    (hxs : sumVectors xs =
      (fun j => effectiveBudget I q * remaining j)) :
    ∀ j, (xs.map fun x => x j).sum =
      effectiveBudget I q * remaining j := by
  intro j
  rw [← sumVectors_apply xs j, hxs]

/-- A DP threshold on the weighted coverage vector is exactly the required
zero-acceptance-plus-hit-mass inequality. -/
theorem coverage_threshold_to_mass {k : ℕ} (weight : Fin k → ℚ)
    (accepted coverage : Fin k → ℕ) (beta : ℚ)
    (hthreshold : 1 - weightedCount weight accepted - beta ≤
      weightedCount weight coverage) :
    1 - beta ≤ weightedCount weight accepted +
      weightedCount weight coverage := by
  unfold weightedCount at *
  linarith

/-- A successful DP decision produces a seed plan with the promised mass
bounds, by realizing its per-coordinate coverage vectors as checks. -/
theorem dpFeasible_to_planFeasible {k : ℕ} (I : Instance k) (q : ℕ)
    (alpha beta : ℚ) (h : DPFeasible I q alpha beta) :
    PlanFeasible I q alpha beta := by
  change ∃ plan : SeedPlan I (effectiveBudget I q),
    zeroAcceptanceMass plan ≤ alpha ∧
    ∀ i : Fin I.coordinates, 1 - beta ≤ zeroAcceptanceMass plan + hitMass plan i
  classical
  obtain ⟨accepted, hacceptedBox, hzero, hstate⟩ :=
    dpFeasible_witness I q alpha beta h
  have haccepted : ∀ j, accepted j ≤ I.seeds j :=
    fun j => (mem_box_iff I.seeds accepted).mp hacceptedBox j
  obtain ⟨xs, hlen, hproperties, hsum⟩ :=
    dpFeasible_coverage_sequence I q alpha beta accepted hstate
  let e : Fin xs.length ≃ Fin I.coordinates := {
    toFun := Fin.cast hlen
    invFun := Fin.cast hlen.symm
    left_inv := by intro i; simp
    right_inv := by intro i; simp
  }
  let coverage : Fin I.coordinates → Fin k → ℕ :=
    fun i j => xs.get (e.symm i) j
  have hcap : ∀ i j, coverage i j ≤ I.seeds j - accepted j := by
    intro i j
    have hmem : xs.get (e.symm i) ∈ xs := List.get_mem xs _
    exact (mem_box_iff _ _).mp (hproperties _ hmem).1 j
  have hsum_j : ∀ j, (∑ i : Fin I.coordinates, coverage i j) =
      effectiveBudget I q * (I.seeds j - accepted j) := by
    intro j
    calc
      (∑ i : Fin I.coordinates, coverage i j) =
          ∑ i : Fin xs.length, (xs.get i) j := by
        symm
        apply Fintype.sum_equiv e
        intro i
        simp [coverage, e]
      _ = sumVectors xs j :=
        (sumVectors_apply_eq_index_sum xs j).symm
      _ = effectiveBudget I q * (I.seeds j - accepted j) := by
        rw [hsum]
  obtain ⟨plan, hplanAccepted, hplanCoverage⟩ :=
    exists_seedPlan_with_coverage I q accepted coverage haccepted hcap hsum_j
  refine ⟨plan, ?_, ?_⟩
  · change zeroAcceptanceMass plan ≤ alpha
    rw [show zeroAcceptanceMass plan =
      weightedCount I.weight accepted from ?_]
    · exact hzero
    · unfold zeroAcceptanceMass weightedCount
      simp_rw [hplanAccepted]
      simp [mul_comm]
  · intro i
    let cov : Fin k → ℕ :=
      coverage (e ⟨i.val, by simpa [hlen] using i.isLt⟩)
    have hthreshold :
        1 - weightedCount I.weight accepted - beta ≤ weightedCount I.weight cov := by
      have hmem : xs.get (e.symm
          ⟨i.val, by simpa [hlen] using i.isLt⟩) ∈ xs := List.get_mem xs _
      have ht := (hproperties _ hmem).2
      simpa [cov, coverage, e] using ht
    have hmass := coverage_threshold_to_mass I.weight accepted cov beta hthreshold
    have hzeroEq : zeroAcceptanceMass plan =
        weightedCount I.weight accepted := by
      unfold zeroAcceptanceMass weightedCount
      simp_rw [hplanAccepted]
      simp [mul_comm]
    have hhitEq : hitMass plan i = weightedCount I.weight cov := by
      unfold hitMass weightedCount cov
      simp_rw [hplanCoverage]
      simp [e]
    rw [hzeroEq, hhitEq]
    exact hmass


end FixedWeightClassesCoveringDP

-- Source module: PlansToDP

set_option autoImplicit false

namespace FixedWeightClassesCoveringDP

/-- Per-class, per-coordinate hit counts contributed by non-accepting seeds. -/
def planHitCount {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (i : Fin I.coordinates) : ℕ :=
  ((Finset.univ.filter fun s : Fin (I.seeds j) =>
    s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s).card)

/-- A column's hit count cannot exceed the number of seeds that did not
accept on the zero input. -/
theorem planHitCount_le_nonaccepting {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (i : Fin I.coordinates) :
    planHitCount plan j i ≤ I.seeds j - (plan.acceptsZero j).card := by
  classical
  unfold planHitCount
  let eligible : Finset (Fin (I.seeds j)) :=
    Finset.univ \ plan.acceptsZero j
  have hsub : (Finset.univ.filter fun s : Fin (I.seeds j) =>
      s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s) ⊆ eligible := by
    intro s hs
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.1⟩
  have hcard := Finset.card_le_card hsub
  have hcomp : eligible.card = I.seeds j - (plan.acceptsZero j).card := by
    simp [eligible, Finset.card_sdiff_of_subset]
  omega

/-- A chosen coverage vector advances a state through one DP transition. -/
theorem dpStep_add_mem {k : ℕ} (weight : Fin k → ℚ)
    (remaining : Fin k → ℕ) (needed : ℚ)
    (states : Finset (Fin k → ℕ)) (state hits : Fin k → ℕ)
    (hstate : state ∈ states)
    (hhits : hits ∈ box remaining)
    (hthreshold : needed ≤ weightedCount weight hits) :
    state + hits ∈ dpStep weight remaining needed states := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(state, hits), ?_, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hstate, hhits⟩, ?_⟩
  exact hthreshold

/-- Any list of coordinate choices whose vectors meet the per-coordinate
transition conditions gives a state in the corresponding DP run. -/
theorem dpStates_list_choices {k : ℕ} (n : ℕ)
    (weight : Fin k → ℚ) (remaining : Fin k → ℕ) (needed : ℚ)
    (choices : Fin n → (Fin k → ℕ))
    (hbox : ∀ i, choices i ∈ box remaining)
    (hthreshold : ∀ i, needed ≤ weightedCount weight (choices i)) :
    (∑ i : Fin n, choices i) ∈ dpStates n weight remaining needed := by
  classical
  induction n with
  | zero =>
      simp [dpStates, dpRunAndCost]
  | succ n ih =>
      simp only [dpStates, dpRunAndCost, List.range_succ,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      let prev : Fin n → Fin k → ℕ := fun i => choices (Fin.castSucc i)
      have hpbox : ∀ i, prev i ∈ box remaining := fun i => hbox (Fin.castSucc i)
      have hpthreshold : ∀ i, needed ≤ weightedCount weight (prev i) :=
        fun i => hthreshold (Fin.castSucc i)
      have hp : (∑ i : Fin n, prev i) ∈
          dpStates n weight remaining needed :=
        ih prev hpbox hpthreshold
      have hlastbox : choices (Fin.last n) ∈ box remaining :=
        hbox (Fin.last n)
      have hlastthreshold : needed ≤ weightedCount weight (choices (Fin.last n)) :=
        hthreshold (Fin.last n)
      have hstep := dpStep_add_mem weight remaining needed
        (dpStates n weight remaining needed) (∑ i : Fin n, prev i)
        (choices (Fin.last n)) hp hlastbox hlastthreshold
      simpa [dpStates, dpRunAndCost, prev, Fin.sum_univ_castSucc] using hstep


/-- The hit vector's weighted count is exactly the plan's hit mass. -/
theorem weightedCount_planHitCount {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (i : Fin I.coordinates) :
    weightedCount I.weight (fun j => planHitCount plan j i) =
      hitMass plan i := by
  simp [weightedCount, hitMass, planHitCount]

/-- Across coordinates, each non-accepting seed contributes exactly its
scheduled number of checks. -/
theorem planHitCount_sum_eq {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) :
    (∑ i : Fin I.coordinates, planHitCount plan j i) =
      (I.seeds j - (plan.acceptsZero j).card) * q := by
  classical
  let rows : Finset (Fin (I.seeds j)) :=
    Finset.univ \ plan.acceptsZero j
  have h := incidence_sum_by_columns rows (plan.checks j)
  have hleft :
      (∑ i : Fin I.coordinates, planHitCount plan j i) =
        ∑ i : Fin I.coordinates, (rows.filter fun s => i ∈ plan.checks j s).card := by
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg Finset.card
    ext s
    simp [rows]
  have hright :
      (∑ s ∈ rows, (plan.checks j s).card) =
        (I.seeds j - (plan.acceptsZero j).card) * q := by
    have hrows : rows.card = I.seeds j - (plan.acceptsZero j).card := by
      simp [rows, Finset.card_sdiff_of_subset]
    calc
      (∑ s ∈ rows, (plan.checks j s).card) =
          ∑ s ∈ rows, q := by
            apply Finset.sum_congr rfl
            intro s hs
            have hnot : s ∉ plan.acceptsZero j :=
              (Finset.mem_sdiff.mp hs).2
            exact plan.checks_size j s hnot
      _ = rows.card * q := by simp
      _ = (I.seeds j - (plan.acceptsZero j).card) * q := by rw [hrows]
  calc
    (∑ i : Fin I.coordinates, planHitCount plan j i) =
        ∑ s ∈ rows, (plan.checks j s).card := by
          rw [hleft]
          exact h
    _ = (I.seeds j - (plan.acceptsZero j).card) * q := hright

/-- A feasible seed plan supplies all transitions required by the exact DP. -/
theorem planFeasible_implies_dpFeasible {k : ℕ} (I : Instance k)
    (q : ℕ) (alpha beta : ℚ)
    (hplan : PlanFeasible I q alpha beta) : DPFeasible I q alpha beta := by
  classical
  obtain ⟨plan, hzero, hcover⟩ := hplan
  let accepted : Fin k → ℕ := fun j => (plan.acceptsZero j).card
  let remaining : Fin k → ℕ := fun j => I.seeds j - accepted j
  let choices : Fin I.coordinates → (Fin k → ℕ) :=
    fun i j => planHitCount plan j i
  have haccepted : accepted ∈ box I.seeds := by
    apply (mem_box_iff _ _).2
    intro j
    simpa [accepted] using Finset.card_le_univ (plan.acceptsZero j)
  have hzeroeq : weightedCount I.weight accepted = zeroAcceptanceMass plan := by
    simp [weightedCount, zeroAcceptanceMass, accepted, mul_comm]
  have hchoices_box : ∀ i, choices i ∈ box remaining := by
    intro i
    apply (mem_box_iff _ _).2
    intro j
    exact planHitCount_le_nonaccepting plan j i
  have hchoices_threshold :
      ∀ i, 1 - weightedCount I.weight accepted - beta ≤
        weightedCount I.weight (choices i) := by
    intro i
    rw [hzeroeq, weightedCount_planHitCount]
    have hc := hcover i
    linarith
  have hstate := dpStates_list_choices I.coordinates I.weight remaining
    (1 - weightedCount I.weight accepted - beta) choices
    hchoices_box hchoices_threshold
  have hterminal :
      (∑ i : Fin I.coordinates, choices i) =
        fun j => effectiveBudget I q * remaining j := by
    funext x
    rw [Fintype.sum_apply]
    change (∑ i : Fin I.coordinates, planHitCount plan x i) =
      effectiveBudget I q * (I.seeds x - accepted x)
    simpa [effectiveBudget, remaining, accepted, Nat.mul_comm] using
      (planHitCount_sum_eq plan x)
  have hmember :
      (fun j => effectiveBudget I q * (I.seeds j - accepted j)) ∈
        dpStates I.coordinates I.weight remaining
          (1 - weightedCount I.weight accepted - beta) := by
    rw [← hterminal]
    simpa [dpStates] using hstate
  have htest :
      0 < ((box I.seeds).filter
        (fun v => weightedCount I.weight v ≤ alpha ∧
          (fun j => effectiveBudget I q * (I.seeds j - v j)) ∈
            dpStates I.coordinates I.weight
              (fun j => I.seeds j - v j)
              (1 - weightedCount I.weight v - beta))).card := by
    apply Finset.card_pos.mpr
    refine ⟨accepted, Finset.mem_filter.mpr ⟨haccepted, ?_⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hzeroeq]
      exact hzero
    · simpa [remaining] using hmember
  change dpFeasibleBool I q alpha beta = true
  simp [dpFeasibleBool, htest]

end FixedWeightClassesCoveringDP

-- Source module: AdaptiveExtract

namespace FixedWeightClassesCoveringDP

/-- The query sequence on the all-zero oracle, beginning at an arbitrary history. -/
def zeroQueries {k : ℕ} {I : Instance k} (alg : AdaptiveAlgorithm I)
    (j : Fin k) (seed : Fin (I.seeds j)) :
    ℕ → List (Fin I.coordinates × Bool) → List (Fin I.coordinates)
  | 0, _ => []
  | fuel + 1, history =>
      match alg.next j seed history with
      | none => []
      | some i => i :: zeroQueries alg j seed fuel (history ++ [(i, false)])

/-- A zero-path trace uses at most the available query budget. -/
theorem zeroQueries_length_le {k : ℕ} {I : Instance k} (alg : AdaptiveAlgorithm I)
    (j : Fin k) (seed : Fin (I.seeds j)) (fuel : ℕ)
    (history : List (Fin I.coordinates × Bool)) :
    (zeroQueries alg j seed fuel history).length ≤ fuel := by
  induction fuel generalizing history with
  | zero => simp [zeroQueries]
  | succ fuel ih =>
    cases hnext : alg.next j seed history with
    | none => simp [zeroQueries, hnext]
    | some i =>
      simp only [zeroQueries, hnext, List.length_cons, Nat.succ_le_succ_iff]
      exact ih _

/-- If the marked coordinate is not queried on the zero path, the marked and
zero executions have identical output. -/
theorem run_marked_eq_zero_of_unqueried {k : ℕ} {I : Instance k}
    (alg : AdaptiveAlgorithm I) (j : Fin k) (seed : Fin (I.seeds j))
    (marked : Fin I.coordinates) (fuel : ℕ)
    (history : List (Fin I.coordinates × Bool))
    (hnot : marked ∉ zeroQueries alg j seed fuel history) :
    AdaptiveAlgorithm.run alg j seed (markedOracle marked) fuel history =
      AdaptiveAlgorithm.run alg j seed zeroOracle fuel history := by
  induction fuel generalizing history with
  | zero => rfl
  | succ fuel ih =>
    cases hnext : alg.next j seed history with
    | none => simp [AdaptiveAlgorithm.run, hnext]
    | some i =>
      have hparts : marked ≠ i ∧
          marked ∉ zeroQueries alg j seed fuel (history ++ [(i, false)]) := by
        simpa [zeroQueries, hnext] using hnot
      have hanswer : markedOracle marked i = false := by
        simp [markedOracle, Ne.symm hparts.1]
      simp only [AdaptiveAlgorithm.run, hnext, hanswer, zeroOracle]
      exact ih _ hparts.2

/-- A seed that rejects zero but accepts a marked input must query that mark
on its all-zero path. -/
theorem marked_acceptance_requires_zero_query {k : ℕ} {I : Instance k}
    (alg : AdaptiveAlgorithm I) (j : Fin k) (seed : Fin (I.seeds j))
    (marked : Fin I.coordinates) (fuel : ℕ)
    (hzero : AdaptiveAlgorithm.run alg j seed zeroOracle fuel [] = false)
    (hmarked : AdaptiveAlgorithm.run alg j seed (markedOracle marked) fuel [] = true) :
    marked ∈ (zeroQueries alg j seed fuel []).toFinset := by
  classical
  by_contra hnot
  have hnot' : marked ∉ zeroQueries alg j seed fuel [] := by simpa using hnot
  have heq := run_marked_eq_zero_of_unqueried alg j seed marked fuel [] hnot'
  rw [hzero] at heq
  rw [hmarked] at heq
  contradiction

/-- Pad each zero-path trace to the effective budget without losing any
queried coordinate, then use zero-path acceptance as the plan's accept set. -/
theorem exists_zeroPathPlan {k : ℕ} {I : Instance k}
    (alg : AdaptiveAlgorithm I) (q : ℕ) :
    ∃ plan : SeedPlan I (effectiveBudget I q),
      (∀ j, plan.acceptsZero j = Finset.univ.filter
        (fun seed => AdaptiveAlgorithm.run alg j seed zeroOracle q [] = true)) ∧
      (∀ j seed marked,
        AdaptiveAlgorithm.run alg j seed zeroOracle q [] = false →
        AdaptiveAlgorithm.run alg j seed (markedOracle marked) q [] = true →
        marked ∈ plan.checks j seed) := by
  classical
  have hsets : ∀ (j : Fin k) (seed : Fin (I.seeds j)),
      ∃ chosen : Finset (Fin I.coordinates),
        (zeroQueries alg j seed q []).toFinset ⊆ chosen ∧
          chosen.card = effectiveBudget I q := by
    intro j seed
    have hq : (zeroQueries alg j seed q []).toFinset.card ≤ q :=
      (List.toFinset_card_le _).trans (zeroQueries_length_le alg j seed q [])
    have hn : (zeroQueries alg j seed q []).toFinset.card ≤ I.coordinates := by
      simpa using Finset.card_le_univ (zeroQueries alg j seed q []).toFinset
    apply Finset.exists_superset_card_eq
    · exact Nat.le_min.mpr ⟨hq, hn⟩
    · simpa [effectiveBudget] using (Nat.min_le_right q I.coordinates)
  choose checks hsubset hcard using hsets
  let plan : SeedPlan I (effectiveBudget I q) := {
    acceptsZero := fun j => Finset.univ.filter
      (fun seed => AdaptiveAlgorithm.run alg j seed zeroOracle q [] = true)
    checks := checks
    checks_size := by
      intro j seed _
      exact hcard j seed }
  refine ⟨plan, ?_, ?_⟩
  · intro j
    rfl
  · intro j seed marked hzero hmarked
    exact hsubset j seed
      (marked_acceptance_requires_zero_query alg j seed marked q hzero hmarked)

end FixedWeightClassesCoveringDP

-- Source module: AdaptiveMass


namespace FixedWeightClassesCoveringDP
open scoped BigOperators

/-- If every marked-positive seed either accepts the zero input or queries the
marked coordinate on that input, its success mass is bounded by zero accepts
plus zero-path query hits. -/
theorem adaptive_mass_bound {k : ℕ} {I : Instance k}
    {fuel planBudget : ℕ}
    (alg : AdaptiveAlgorithm I) (plan : SeedPlan I planBudget)
    (marked : Fin I.coordinates)
    (haccept : ∀ j : Fin k, plan.acceptsZero j =
      Finset.univ.filter (fun s : Fin (I.seeds j) =>
        AdaptiveAlgorithm.run alg j s zeroOracle fuel [] = true))
    (hquery : ∀ j : Fin k, ∀ s : Fin (I.seeds j),
      AdaptiveAlgorithm.run alg j s zeroOracle fuel [] = false →
      AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = true →
      marked ∈ plan.checks j s) :
    1 - adaptiveFalseNegativeMass alg fuel marked ≤
      zeroAcceptanceMass plan + hitMass plan marked := by
  classical
  have hcard (j : Fin k) :
      (Finset.univ.filter (fun s : Fin (I.seeds j) =>
        AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card +
        (plan.acceptsZero j).card +
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card ≥
          I.seeds j := by
    let good : Finset (Fin (I.seeds j)) := Finset.univ.filter fun s =>
      AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = true
    let bad : Finset (Fin (I.seeds j)) := Finset.univ \ good
    let hit : Finset (Fin (I.seeds j)) := Finset.univ.filter fun s =>
      s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s
    have hgood_sub : good ⊆ plan.acceptsZero j ∪ hit := by
      intro s hs
      have hmarked := (Finset.mem_filter.mp hs).2
      by_cases hz : AdaptiveAlgorithm.run alg j s zeroOracle fuel [] = true
      · apply Finset.mem_union.mpr
        left
        rw [haccept j]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hz⟩
      · have hzfalse : AdaptiveAlgorithm.run alg j s zeroOracle fuel [] = false := by
          cases he : AdaptiveAlgorithm.run alg j s zeroOracle fuel [] <;> simp_all
        have hcheck := hquery j s hzfalse hmarked
        have hnot : s ∉ plan.acceptsZero j := by
          intro hsaccept
          have hmem : s ∈ Finset.univ.filter
              (fun x : Fin (I.seeds j) =>
                AdaptiveAlgorithm.run alg j x zeroOracle fuel [] = true) := by
            rw [← haccept j]
            exact hsaccept
          exact hz (Finset.mem_filter.mp hmem).2
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ s, hnot, hcheck⟩))
    have hgood_card : good.card ≤ (plan.acceptsZero j).card +
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card := by
      simpa [hit] using
        (Finset.card_le_card hgood_sub).trans (Finset.card_union_le _ _)
    have hfalseSet :
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)) =
        Finset.univ \ good := by
      ext s
      simp [good]
    have hpartition : good.card +
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card =
          I.seeds j := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (I.seeds j))))
        (p := fun s => AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = true)
      simp only [Finset.card_univ] at hp
      simpa [good, hfalseSet] using hp
    omega
  have hweighted (j : Fin k) :
      (I.seeds j : ℚ) * I.weight j ≤
        (((Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) * I.weight j +
          ((plan.acceptsZero j).card : ℚ) * I.weight j +
          ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
            s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card : ℚ) * I.weight j) := by
    have hc : I.seeds j ≤
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card +
        (plan.acceptsZero j).card +
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card := hcard j
    have hcast : (I.seeds j : ℚ) ≤
        ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) +
        (plan.acceptsZero j).card + (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card := by
      exact_mod_cast hc
    calc
      (I.seeds j : ℚ) * I.weight j ≤
          (((Finset.univ.filter (fun s : Fin (I.seeds j) =>
            AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) +
            (plan.acceptsZero j).card + (Finset.univ.filter
              (fun s : Fin (I.seeds j) =>
                s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card) *
              I.weight j :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt (I.weight_pos j))
      _ = _ := by push_cast; ring
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun j _ => hweighted j)
  have htotal :
      1 ≤ adaptiveFalseNegativeMass alg fuel marked +
        zeroAcceptanceMass plan + hitMass plan marked := by
    rw [← I.normalized]
    calc
      (∑ j : Fin k, (I.seeds j : ℚ) * I.weight j) ≤
          ∑ j : Fin k,
            (((Finset.univ.filter (fun s : Fin (I.seeds j) =>
              AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) * I.weight j +
              ((plan.acceptsZero j).card : ℚ) * I.weight j +
              ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
                s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card : ℚ) * I.weight j) := by
        exact hsum
      _ = adaptiveFalseNegativeMass alg fuel marked +
          zeroAcceptanceMass plan + hitMass plan marked := by
        simp only [adaptiveFalseNegativeMass, zeroAcceptanceMass, hitMass,
          Finset.sum_add_distrib, mul_comm]
  exact (sub_le_iff_le_add).2 (by simpa [add_assoc, add_comm, add_left_comm] using htotal)


end FixedWeightClassesCoveringDP

-- Source module: ZeroMass

namespace FixedWeightClassesCoveringDP

/-- A plan that marks exactly the zero-input accepting seeds has the same
zero-acceptance mass as the adaptive algorithm's false-positive mass. -/
theorem zeroPathPlan_falsePositive_eq {k : ℕ} {I : Instance k}
    {budget : ℕ} (plan : SeedPlan I budget) (alg : AdaptiveAlgorithm I)
    (fuel : ℕ)
    (hacc : ∀ j : Fin k, plan.acceptsZero j = Finset.univ.filter
      (fun seed => AdaptiveAlgorithm.run alg j seed zeroOracle fuel [] = true)) :
    zeroAcceptanceMass plan = adaptiveFalsePositiveMass alg fuel := by
  classical
  unfold zeroAcceptanceMass adaptiveFalsePositiveMass
  apply Finset.sum_congr rfl
  intro j hj
  rw [hacc j]
  exact mul_comm _ _

end FixedWeightClassesCoveringDP

-- Source module: AdaptiveToPlan

namespace FixedWeightClassesCoveringDP

/-- An adaptive randomized algorithm induces a zero-path plan with no larger
false-positive or worst-coordinate false-negative mass. -/
theorem adaptiveFeasible_to_planFeasible {k : ℕ} (I : Instance k) (q : ℕ)
    (alpha beta : ℚ) (h : AdaptiveFeasible I q alpha beta) :
    PlanFeasible I q alpha beta := by
  obtain ⟨alg, hfalsePositive, hfalseNegative⟩ := h
  obtain ⟨plan, hacc, hquery⟩ := exists_zeroPathPlan alg q
  change ∃ plan : SeedPlan I (effectiveBudget I q),
    zeroAcceptanceMass plan ≤ alpha ∧
      ∀ i : Fin I.coordinates, 1 - beta ≤ zeroAcceptanceMass plan + hitMass plan i
  refine ⟨plan, ?_, ?_⟩
  · rw [zeroPathPlan_falsePositive_eq plan alg q hacc]
    exact hfalsePositive
  · intro marked
    have hmass := adaptive_mass_bound (fuel := q) alg plan marked hacc
      (fun j seed => hquery j seed marked)
    exact (sub_le_sub_left (hfalseNegative marked) 1).trans hmass

end FixedWeightClassesCoveringDP

-- Source module: AdaptivePlans
set_option autoImplicit false

namespace FixedWeightClassesCoveringDP

open scoped BigOperators

/-- A plan is implemented by querying its listed distinct coordinates in the
finite-set order, then accepting iff the seed accepts zero or a query returned
true. -/
noncomputable def planAlgorithm {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) : AdaptiveAlgorithm I where
  next j s history :=
    if s ∈ plan.acceptsZero j then none
    else (plan.checks j s).toList[history.length]?
  answer j s history :=
    s ∈ plan.acceptsZero j || history.any (fun entry => entry.2)

theorem planAlgorithm_next_mem {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (history : List (Fin I.coordinates × Bool))
    (i : Fin I.coordinates)
    (hnext : (planAlgorithm plan).next j s history = some i) :
    i ∈ plan.checks j s := by
  classical
  have hget :
      (plan.checks j s).toList[history.length]? = some i := by
    by_cases hacc : s ∈ plan.acceptsZero j
    · simp [planAlgorithm, hacc] at hnext
    · simpa [planAlgorithm, hacc] using hnext
  obtain ⟨hbound, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
  apply Finset.mem_toList.mp
  rw [← hvalue]
  exact List.getElem_mem hbound
theorem planAlgorithm_answer_on_zero {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (history : List (Fin I.coordinates × Bool))
    (hzero : ∀ entry ∈ history, entry.2 = false) :
    (planAlgorithm plan).answer j s history = (s ∈ plan.acceptsZero j) := by
  classical
  simp only [planAlgorithm]
  have hfalse : history.any (fun entry => entry.2) = false := by
    cases h : history.any (fun entry => entry.2) with
    | false => rfl
    | true =>
      obtain ⟨entry, hem, heq⟩ := List.any_eq_true.mp h
      have hentry := hzero entry hem
      simp [hentry] at heq
  simp [hfalse]

theorem planAlgorithm_run_zero {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (fuel : ℕ) (history : List (Fin I.coordinates × Bool))
    (hzero : ∀ entry ∈ history, entry.2 = false) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s zeroOracle fuel history =
      (s ∈ plan.acceptsZero j) := by
  induction fuel generalizing history with
  | zero =>
      exact planAlgorithm_answer_on_zero plan j s history hzero
  | succ fuel ih =>
      simp only [AdaptiveAlgorithm.run]
      cases hnext : (planAlgorithm plan).next j s history with
      | none =>
          exact planAlgorithm_answer_on_zero plan j s history hzero
      | some i =>
          apply ih
          intro entry hem
          simp only [List.mem_append, List.mem_singleton] at hem
          rcases hem with hmem | heq
          · exact hzero entry hmem
          · simp [heq, zeroOracle]

theorem planAlgorithm_run_semantics {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (hnot : s ∉ plan.acceptsZero j)
    (oracle : Fin I.coordinates → Bool) (fuel : ℕ)
    (history : List (Fin I.coordinates × Bool))
    (hbound : history.length ≤ (plan.checks j s).toList.length) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s oracle fuel history =
      (history.any (fun entry => entry.2) ||
        (((plan.checks j s).toList.drop history.length).take fuel).any oracle) := by
  induction fuel generalizing history with
  | zero =>
      simp [AdaptiveAlgorithm.run, planAlgorithm, hnot]
  | succ fuel ih =>
      let checks := (plan.checks j s).toList
      have hadd : fuel + 1 = Nat.succ fuel := by omega
      rw [hadd]
      by_cases hpos : history.length < checks.length
      · let i := checks[history.length]
        have hdrop : checks.drop history.length =
            i :: checks.drop (history.length + 1) :=
          List.drop_eq_getElem_cons hpos
        have hnext :
            (planAlgorithm plan).next j s history = some i := by
          simp only [planAlgorithm, hnot]
          change (plan.checks j s).toList[history.length]? = some i
          rw [List.getElem?_eq_getElem hpos]
        have hbound0 : history.length ≤ checks.length := by
          simpa [checks] using hbound
        have hbound' :
            (history ++ [(i, oracle i)]).length ≤ checks.length := by
          simp
          omega
        change (match (planAlgorithm plan).next j s history with
          | none => (planAlgorithm plan).answer j s history
          | some a => AdaptiveAlgorithm.run (planAlgorithm plan) j s oracle fuel
              (history ++ [(a, oracle a)])) = _
        rw [hnext]
        dsimp
        rw [ih (history ++ [(i, oracle i)]) hbound']
        have hdrop' :
            (plan.checks j s).toList.drop history.length =
              i :: (plan.checks j s).toList.drop (history.length + 1) := hdrop
        rw [hdrop']
        simp only [List.length_append, List.length_singleton, List.take_succ_cons,
          List.any_append, List.any_cons, List.any_nil, Bool.false_or, Bool.or_assoc]
      · have hbound0 : history.length ≤ checks.length := by
          simpa [checks] using hbound
        have heq : history.length = checks.length := by omega
        have hnext : (planAlgorithm plan).next j s history = none := by
          simp only [planAlgorithm, hnot]
          change checks[history.length]? = none
          exact List.getElem?_eq_none (by omega)
        change (match (planAlgorithm plan).next j s history with
          | none => (planAlgorithm plan).answer j s history
          | some a => AdaptiveAlgorithm.run (planAlgorithm plan) j s oracle fuel
              (history ++ [(a, oracle a)])) = _
        rw [hnext]
        have hdrop : (plan.checks j s).toList.drop history.length = [] := by
          rw [heq]
          exact List.drop_length
        simp [planAlgorithm, hnot, hdrop]

theorem planAlgorithm_run_accept {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (hacc : s ∈ plan.acceptsZero j)
    (oracle : Fin I.coordinates → Bool) (fuel : ℕ)
    (history : List (Fin I.coordinates × Bool)) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s oracle fuel history = true := by
  induction fuel generalizing history with
  | zero => simp [AdaptiveAlgorithm.run, planAlgorithm, hacc]
  | succ fuel ih =>
      simp only [AdaptiveAlgorithm.run]
      simp [planAlgorithm, hacc, ih]

theorem planAlgorithm_run_marked {k : ℕ} {I : Instance k} {q b : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (hq : (plan.checks j s).card ≤ b)
    (oracle : Fin I.coordinates → Bool) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s oracle b [] =
      (s ∈ plan.acceptsZero j || (plan.checks j s).toList.any oracle) := by
  classical
  by_cases hacc : s ∈ plan.acceptsZero j
  · rw [planAlgorithm_run_accept plan j s hacc oracle b []]
    simp [hacc]
  · have hbound : 0 ≤ (plan.checks j s).toList.length := Nat.zero_le _
    have hrun := planAlgorithm_run_semantics plan j s hacc oracle b [] hbound
    have hlen : (plan.checks j s).toList.length ≤ b := by
      simpa using hq
    rw [hrun]
    simp [hacc, List.take_of_length_le hlen]

theorem planAlgorithm_run_markedOracle {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (s : Fin (I.seeds j))
    (i : Fin I.coordinates) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s (markedOracle i) q [] =
      (s ∈ plan.acceptsZero j || decide (i ∈ plan.checks j s)) := by
  classical
  have hany :
      (plan.checks j s).toList.any (markedOracle i) =
        decide (i ∈ plan.checks j s) := by
    by_cases hmem : i ∈ plan.checks j s
    · have htrue :
          (plan.checks j s).toList.any (markedOracle i) = true :=
        List.any_eq_true.mpr
          ⟨i, Finset.mem_toList.mpr hmem, by simp [markedOracle]⟩
      simp [hmem, htrue]
    · have hfalse :
          (plan.checks j s).toList.any (markedOracle i) = false := by
        cases hany : (plan.checks j s).toList.any (markedOracle i) with
        | false => rfl
        | true =>
            obtain ⟨x, hx, hmarked⟩ := List.any_eq_true.mp hany
            have hxi : x ≠ i := by
              intro heq
              subst x
              exact hmem (Finset.mem_toList.mp hx)
            simp [markedOracle, hxi] at hmarked
      simp [hmem, hfalse]
  by_cases hacc : s ∈ plan.acceptsZero j
  · rw [planAlgorithm_run_accept plan j s hacc (markedOracle i) q []]
    simp [hacc]
  · have hcard : (plan.checks j s).card = q := plan.checks_size j s hacc
    have hq : (plan.checks j s).card ≤ q := by rw [hcard]
    have hrun := planAlgorithm_run_marked plan j s hq (markedOracle i)
    rw [hrun]
    simp [hacc, hany]
theorem planAlgorithm_run_markedOracle_budget {k : ℕ} {I : Instance k}
    {q b : ℕ} (plan : SeedPlan I q) (j : Fin k)
    (s : Fin (I.seeds j)) (i : Fin I.coordinates) (hq : q ≤ b) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s (markedOracle i) b [] =
      (s ∈ plan.acceptsZero j || decide (i ∈ plan.checks j s)) := by
  classical
  by_cases hacc : s ∈ plan.acceptsZero j
  · rw [planAlgorithm_run_accept plan j s hacc (markedOracle i) b []]
    simp [hacc]
  · have hcard : (plan.checks j s).card = q := plan.checks_size j s hacc
    have hq' : (plan.checks j s).card ≤ b := by
      simpa [hcard] using hq
    have hrun := planAlgorithm_run_marked plan j s hq' (markedOracle i)
    have hrunExact := planAlgorithm_run_markedOracle plan j s i
    have hrunAtQ :
        AdaptiveAlgorithm.run (planAlgorithm plan) j s (markedOracle i) q [] =
          (s ∈ plan.acceptsZero j ||
            (plan.checks j s).toList.any (markedOracle i)) :=
      planAlgorithm_run_marked plan j s (by rw [hcard]) (markedOracle i)
    rw [hrunAtQ] at hrunExact
    have hany :
        (plan.checks j s).toList.any (markedOracle i) =
          decide (i ∈ plan.checks j s) := by
      simpa [hacc] using hrunExact
    rw [hrun]
    simp [hacc, hany]

theorem planAlgorithm_accepts_marked_iff {k : ℕ} {I : Instance k}
    {q b : ℕ} (plan : SeedPlan I q) (j : Fin k)
    (s : Fin (I.seeds j)) (i : Fin I.coordinates) (hq : q ≤ b) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s (markedOracle i) b [] = true ↔
      s ∈ plan.acceptsZero j ∨ i ∈ plan.checks j s := by
  rw [planAlgorithm_run_markedOracle_budget plan j s i hq]
  simp

theorem plan_seed_partition_card {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (j : Fin k) (i : Fin I.coordinates) :
    (Finset.univ.filter fun s : Fin (I.seeds j) =>
        s ∉ plan.acceptsZero j ∧ i ∉ plan.checks j s).card +
      (plan.acceptsZero j).card +
      (Finset.univ.filter fun s : Fin (I.seeds j) =>
        s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s).card =
      I.seeds j := by
  classical
  let A := plan.acceptsZero j
  let F := Finset.univ.filter fun s : Fin (I.seeds j) =>
    s ∉ plan.acceptsZero j ∧ i ∉ plan.checks j s
  let H := Finset.univ.filter fun s : Fin (I.seeds j) =>
    s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s
  have hAF : Disjoint A F := by
    apply Finset.disjoint_left.mpr
    intro s hsA hsF
    exact (Finset.mem_filter.mp hsF).2.1 hsA
  have hAFH : Disjoint (A ∪ F) H := by
    apply Finset.disjoint_left.mpr
    intro s hsAF hsH
    rcases Finset.mem_union.mp hsAF with hsA | hsF
    · exact (Finset.mem_filter.mp hsH).2.1 hsA
    · exact (Finset.mem_filter.mp hsF).2.2 ((Finset.mem_filter.mp hsH).2.2)
  have hcover : A ∪ F ∪ H = Finset.univ := by
    ext s
    by_cases hA : s ∈ plan.acceptsZero j
    · simp [A, F, H, hA]
    · by_cases hhit : i ∈ plan.checks j s <;> simp [A, F, H, hA, hhit]
  have hcard :
      (A ∪ F ∪ H).card = A.card + F.card + H.card := by
    rw [Finset.card_union_of_disjoint hAFH, Finset.card_union_of_disjoint hAF]
  have huniv : (Finset.univ : Finset (Fin (I.seeds j))).card = I.seeds j := by
    simp
  rw [← hcover] at huniv
  rw [show
      (Finset.univ.filter fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ i ∉ plan.checks j s) = F by rfl]
  rw [show
      (Finset.univ.filter fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s) = H by rfl]
  rw [show plan.acceptsZero j = A by rfl]
  omega

theorem planAlgorithm_reject_iff_not_hit {k : ℕ} {I : Instance k}
    {q b : ℕ} (plan : SeedPlan I q) (j : Fin k)
    (s : Fin (I.seeds j)) (i : Fin I.coordinates) (hq : q ≤ b) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s (markedOracle i) b [] = false ↔
      s ∉ plan.acceptsZero j ∧ i ∉ plan.checks j s := by
  rw [planAlgorithm_run_markedOracle_budget plan j s i hq]
  simp
theorem planAlgorithm_falsePositive_eq {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) :
    adaptiveFalsePositiveMass (planAlgorithm plan) q =
      zeroAcceptanceMass plan := by
  classical
  simp [adaptiveFalsePositiveMass, zeroAcceptanceMass, planAlgorithm_run_zero]
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
  
  
theorem planAlgorithm_marked_exact {k : ℕ} {I : Instance k}
    {q b : ℕ} (plan : SeedPlan I q) (j : Fin k)
    (s : Fin (I.seeds j)) (i : Fin I.coordinates) (hq : q ≤ b) :
    AdaptiveAlgorithm.run (planAlgorithm plan) j s (markedOracle i) b [] = true ↔
      s ∈ plan.acceptsZero j ∨
        (s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s) := by
  rw [planAlgorithm_accepts_marked_iff plan j s i hq]
  by_cases hacc : s ∈ plan.acceptsZero j <;> simp [hacc]



end FixedWeightClassesCoveringDP

-- Source module: PlanMass

namespace FixedWeightClassesCoveringDP
open scoped BigOperators

/-- If all zero-accepting seeds and all marked-checking non-accepting seeds
accept the marked input, their disjoint mass bounds the false-negative mass. -/
theorem plan_mass_bound {k : ℕ} {I : Instance k}
    {fuel planBudget : ℕ}
    (alg : AdaptiveAlgorithm I) (plan : SeedPlan I planBudget)
    (marked : Fin I.coordinates)
    (haccept : ∀ j : Fin k, ∀ s : Fin (I.seeds j),
      s ∈ plan.acceptsZero j →
      AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = true)
    (hhit : ∀ j : Fin k, ∀ s : Fin (I.seeds j),
      s ∉ plan.acceptsZero j → marked ∈ plan.checks j s →
      AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = true) :
    adaptiveFalseNegativeMass alg fuel marked ≤
      1 - zeroAcceptanceMass plan - hitMass plan marked := by
  classical
  have hcard (j : Fin k) :
      (Finset.univ.filter (fun s : Fin (I.seeds j) =>
        AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card +
        (plan.acceptsZero j).card +
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card ≤ I.seeds j := by
    let fn : Finset (Fin (I.seeds j)) := Finset.univ.filter fun s =>
      AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false
    let accepts := plan.acceptsZero j
    let hits : Finset (Fin (I.seeds j)) := Finset.univ.filter fun s =>
      s ∉ accepts ∧ marked ∈ plan.checks j s
    have hdisjAH : Disjoint accepts hits := by
      apply Finset.disjoint_left.mpr
      intro s hsA hsH
      exact (Finset.mem_filter.mp hsH).2.1 hsA
    have hdisjFn : Disjoint fn (accepts ∪ hits) := by
      apply Finset.disjoint_left.mpr
      intro s hsFn hsUnion
      have hfalse := (Finset.mem_filter.mp hsFn).2
      rcases Finset.mem_union.mp hsUnion with hsA | hsH
      · have htrue := haccept j s hsA
        simp [htrue] at hfalse
      · have htrue := hhit j s (Finset.mem_filter.mp hsH).2.1
          (Finset.mem_filter.mp hsH).2.2
        simp [htrue] at hfalse
    have hsub : fn ∪ (accepts ∪ hits) ⊆ Finset.univ := by
      intro s hs
      exact Finset.mem_univ s
    have htotalCard : (fn ∪ (accepts ∪ hits)).card ≤ I.seeds j := by
      calc
        _ ≤ Finset.univ.card := Finset.card_le_card hsub
        _ = I.seeds j := by simp
    have hcard_union := Finset.card_union_of_disjoint hdisjFn
    have hcard_ah := Finset.card_union_of_disjoint hdisjAH
    have hfn_eq : fn.card + (accepts ∪ hits).card = (fn ∪ (accepts ∪ hits)).card := hcard_union.symm
    have hah_eq : accepts.card + hits.card = (accepts ∪ hits).card := hcard_ah.symm
    have hhit_eq : hits.card =
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card := by
      rfl
    simpa [fn, accepts, hhit_eq, ← hfn_eq, ← hah_eq, Nat.add_assoc] using htotalCard
  have hweighted (j : Fin k) :
      ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
        AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) * I.weight j +
        ((plan.acceptsZero j).card : ℚ) * I.weight j +
        ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card : ℚ) * I.weight j ≤
        (I.seeds j : ℚ) * I.weight j := by
    have hc :
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card +
          (plan.acceptsZero j).card +
          (Finset.univ.filter (fun s : Fin (I.seeds j) =>
            s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card ≤ I.seeds j := hcard j
    have hcast :
        ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) +
          (plan.acceptsZero j).card +
          (Finset.univ.filter (fun s : Fin (I.seeds j) =>
            s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card ≤ I.seeds j := by
      exact_mod_cast hc
    calc
      ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
        AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) *
          I.weight j +
        (plan.acceptsZero j).card * I.weight j +
        (Finset.univ.filter (fun s : Fin (I.seeds j) =>
          s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card * I.weight j =
        (((Finset.univ.filter (fun s : Fin (I.seeds j) =>
          AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) +
          (plan.acceptsZero j).card + (Finset.univ.filter (fun s : Fin (I.seeds j) =>
            s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card) * I.weight j := by
        push_cast
        ring
      _ ≤ (I.seeds j : ℚ) * I.weight j :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt (I.weight_pos j))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun j _ => hweighted j)
  have htotal :
      adaptiveFalseNegativeMass alg fuel marked + zeroAcceptanceMass plan +
        hitMass plan marked ≤ 1 := by
    rw [← I.normalized]
    calc
      adaptiveFalseNegativeMass alg fuel marked + zeroAcceptanceMass plan +
          hitMass plan marked =
        ∑ j : Fin k,
          (((Finset.univ.filter (fun s : Fin (I.seeds j) =>
            AdaptiveAlgorithm.run alg j s (markedOracle marked) fuel [] = false)).card : ℚ) * I.weight j +
            ((plan.acceptsZero j).card : ℚ) * I.weight j +
            ((Finset.univ.filter (fun s : Fin (I.seeds j) =>
              s ∉ plan.acceptsZero j ∧ marked ∈ plan.checks j s)).card : ℚ) * I.weight j) := by
        simp [adaptiveFalseNegativeMass, zeroAcceptanceMass, hitMass,
          Finset.sum_add_distrib, mul_comm]
      _ ≤ ∑ j : Fin k, (I.seeds j : ℚ) * I.weight j := hsum
  rw [sub_sub]
  exact (le_sub_iff_add_le).2
    (by simpa [add_assoc, add_comm, add_left_comm] using htotal)


end FixedWeightClassesCoveringDP

-- Source module: PlanToAdaptive

namespace FixedWeightClassesCoveringDP

/-- A feasible zero-path seed plan is implemented by querying the planned
coordinates and accepting on the first marked answer. -/
theorem planFeasible_to_adaptiveFeasible {k : ℕ} (I : Instance k)
    (q : ℕ) (alpha beta : ℚ) :
    PlanFeasible I q alpha beta → AdaptiveFeasible I q alpha beta := by
  classical
  rintro ⟨plan, hzero, hcover⟩
  refine ⟨planAlgorithm plan, ?_, ?_⟩
  · have hfp : adaptiveFalsePositiveMass (planAlgorithm plan) q =
        zeroAcceptanceMass plan := by
      simp [adaptiveFalsePositiveMass, zeroAcceptanceMass, planAlgorithm_run_zero]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [hfp]
    exact hzero
  · intro marked
    have hbudget : min q I.coordinates ≤ q := Nat.min_le_left _ _
    have hbound := plan_mass_bound (planAlgorithm plan) plan marked
      (by
        intro j s hs
        exact (planAlgorithm_marked_exact plan j s marked hbudget).mpr (Or.inl hs))
      (by
        intro j s hs hh
        exact (planAlgorithm_marked_exact plan j s marked hbudget).mpr (Or.inr ⟨hs, hh⟩))
    have hcoverage := hcover marked
    linarith

end FixedWeightClassesCoveringDP

-- Source module: FinalAssembly

namespace FixedWeightClassesCoveringDP

/-- The full claim follows once a feasible seed plan is implemented by an
adaptive algorithm within the original query budget. -/
theorem exactDecision_of_plan_to_adaptive
    (hback : ∀ k, ∀ I : Instance k, ∀ q alpha beta,
      PlanFeasible I q alpha beta → AdaptiveFeasible I q alpha beta) :
    ExactDecisionAndMinimum := by
  refine ⟨?_, ?_, fixedClassPolynomialTransitionBound_proof⟩
  · intro k I q alpha beta _ _ _ _
    constructor
    · exact ⟨adaptiveFeasible_to_planFeasible I q alpha beta,
        hback k I q alpha beta⟩
    · exact ⟨planFeasible_implies_dpFeasible I q alpha beta,
        dpFeasible_to_planFeasible I q alpha beta⟩
  · intro k I alpha beta _ _ _ _ q
    exact minimumBudget_characterization I alpha beta q

end FixedWeightClassesCoveringDP

-- Source module: LocalSolution

theorem solution : FixedWeightClassesCoveringDP.ExactDecisionAndMinimum := by
  apply FixedWeightClassesCoveringDP.exactDecision_of_plan_to_adaptive
  intro k I q alpha beta
  exact FixedWeightClassesCoveringDP.planFeasible_to_adaptiveFeasible I q alpha beta


#print axioms solution
