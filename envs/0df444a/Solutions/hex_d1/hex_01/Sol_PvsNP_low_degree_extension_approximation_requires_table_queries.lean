-- Prove2me | solution 1 for PvsNP.low_degree_extension_approximation_requires_table_queries
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:40:43.938879+00:00
-- url     : https://prove2.me/submissions/8137b087-adde-4114-9597-031dbed8937e

import Mathlib

open scoped BigOperators

set_option autoImplicit false

open scoped BigOperators


namespace PvsNP.ApproximateExtensionQueries

variable {Key Sample Value : Type*} [Fintype Key] [Fintype Sample]

/-- Inputs on which the two offered value functions differ. -/
noncomputable def disagreements (a b : Sample → Value) : Finset Sample := by
  classical
  exact Finset.univ.filter fun s => a s ≠ b s

/-- The base execution queried this key. A repeated query only appears once
in this incidence count. -/
noncomputable def spotted (trace : Sample → List Key) (k : Key) : Finset Sample := by
  classical
  exact Finset.univ.filter fun s => k ∈ trace s

private theorem sum_spotted_le (trace : Sample → List Key) :
    (∑ k : Key, (spotted trace k).card) ≤ ∑ s : Sample, (trace s).length := by
  classical
  calc
    (∑ k : Key, (spotted trace k).card) = ∑ s : Sample, (trace s).toFinset.card := by
      unfold spotted
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.card_filter]
      congr 1
      ext k
      simp
    _ ≤ ∑ s : Sample, (trace s).length :=
      Finset.sum_le_sum (fun _ _ => List.toFinset_card_le _)

/-- Any algorithm with the supplied transcript stability pays for pointwise
accuracy whenever all the alternative target functions differ far from the
base target. The targets may be chosen noncanonically and independently. -/
theorem total_disagreements_le (trace : Sample → List Key)
    (base actualBase : Sample → Value) (alternative actualAlternative : Key → Sample → Value)
    (error : ℕ)
    (stable : ∀ k s, k ∉ trace s → actualAlternative k s = actualBase s)
    (baseAccuracy : (disagreements base actualBase).card ≤ error)
    (alternativeAccuracy : ∀ k, (disagreements (alternative k) (actualAlternative k)).card ≤ error) :
    (∑ k : Key, (disagreements base (alternative k)).card) ≤ 2 * error * Fintype.card Key + ∑ s : Sample, (trace s).length := by
  classical
  have perKey (k : Key) :
      (disagreements base (alternative k)).card ≤ 2 * error + (spotted trace k).card := by
    have altAccuracy := alternativeAccuracy k
    have subset : disagreements base (alternative k) ⊆
        (disagreements base actualBase ∪ disagreements (alternative k) (actualAlternative k)) ∪
        spotted trace k := by
      intro s hs
      by_contra outside
      have baseOK : base s = actualBase s := by
        simpa [disagreements] using
          (fun member => outside (Finset.mem_union_left _ (Finset.mem_union_left _ member)) :
            s ∉ disagreements base actualBase)
      have altOK : alternative k s = actualAlternative k s := by
        simpa [disagreements] using
          (fun member => outside (Finset.mem_union_left _ (Finset.mem_union_right _ member)) :
            s ∉ disagreements (alternative k) (actualAlternative k))
      have missed : k ∉ trace s := by
        simpa [spotted] using
          (fun member => outside (Finset.mem_union_right _ member) : s ∉ spotted trace k)
      have same := baseOK.trans ((stable k s missed).symm.trans altOK.symm)
      exact (Finset.mem_filter.mp hs).2 same
    calc
      (disagreements base (alternative k)).card ≤ ((disagreements base actualBase ∪ disagreements (alternative k) (actualAlternative k)) ∪
          spotted trace k).card := Finset.card_le_card subset
      _ ≤ (disagreements base actualBase ∪ disagreements (alternative k) (actualAlternative k)).card +
          (spotted trace k).card := Finset.card_union_le _ _
      _ ≤ (disagreements base actualBase).card +
          (disagreements (alternative k) (actualAlternative k)).card + (spotted trace k).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 * error + (spotted trace k).card := by omega
  calc
    (∑ k : Key, (disagreements base (alternative k)).card) ≤ ∑ k : Key, (2 * error + (spotted trace k).card) :=
      Finset.sum_le_sum (fun k _ => perKey k)
    _ = 2 * error * Fintype.card Key + ∑ k : Key, (spotted trace k).card := by
      rw [Finset.sum_add_distrib]
      simp [Nat.mul_comm]
    _ ≤ 2 * error * Fintype.card Key + ∑ s : Sample, (trace s).length :=
      Nat.add_le_add_left (sum_spotted_le trace) _


/-- Distinct polynomial extensions are far on the full field grid even
when both may use the slack in their admissible degree bound. -/
theorem equal_values_card_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n D : ℕ) (a b : MvPolynomial (Fin n) F) (distinct : a ≠ b)
    (adeg : a.totalDegree ≤ D) (bdeg : b.totalDegree ≤ D) :
    ((Finset.univ.filter fun p : Fin n → F => MvPolynomial.eval p a = MvPolynomial.eval p b).card)
      * Fintype.card F ≤ D * (Fintype.card F)^n := by
  classical
  have nz : a-b ≠ 0 := sub_ne_zero.mpr distinct
  have degree : (a-b).totalDegree ≤ D :=
    (MvPolynomial.totalDegree_sub a b).trans (max_le adeg bdeg)
  have sz := MvPolynomial.schwartz_zippel_totalDegree nz (Finset.univ : Finset F)
  simp only [Fintype.piFinset_univ, Finset.card_univ, map_sub, sub_eq_zero] at sz
  have pF : 0 < Fintype.card F := Fintype.card_pos
  have pN : 0 < (Fintype.card F)^n := pow_pos pF _
  let equalCount :=
    (Finset.univ.filter fun p : Fin n → F => MvPolynomial.eval p a = MvPolynomial.eval p b).card
  have scaled : (equalCount : ℚ≥0) * (Fintype.card F : ℚ≥0) ≤
      ((a-b).totalDegree : ℚ≥0) * ((Fintype.card F : ℚ≥0)^n) :=
    (div_le_div_iff₀ (by exact_mod_cast pN) (by exact_mod_cast pF)).mp sz
  have natural : equalCount * Fintype.card F ≤ (a-b).totalDegree * (Fintype.card F)^n := by
    exact_mod_cast scaled
  exact natural.trans (Nat.mul_le_mul_right _ degree)

/-- Include the verifier's internal coins among the uniformly sampled
arguments. Errors and query incidence are then counted on the same space. -/
theorem sample_card_le_extension_agreement {F Coin : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Coin] (n D : ℕ)
    (a b : MvPolynomial (Fin n) F) (distinct : a ≠ b)
    (adeg : a.totalDegree ≤ D) (bdeg : b.totalDegree ≤ D) :
    (Fintype.card ((Fin n → F) × Coin)) * Fintype.card F ≤
      D * Fintype.card ((Fin n → F) × Coin) +
        (disagreements (fun s : (Fin n → F) × Coin => MvPolynomial.eval s.1 a)
          (fun s => MvPolynomial.eval s.1 b)).card * Fintype.card F := by
  classical
  let equalF := Finset.univ.filter (fun p : Fin n → F => MvPolynomial.eval p a = MvPolynomial.eval p b)
  let equalSamples := Finset.univ.filter
    (fun s : (Fin n → F) × Coin => MvPolynomial.eval s.1 a = MvPolynomial.eval s.1 b)
  let unequalSamples := disagreements (fun s : (Fin n → F) × Coin => MvPolynomial.eval s.1 a)
    (fun s => MvPolynomial.eval s.1 b)
  have split : equalSamples.card + unequalSamples.card = Fintype.card ((Fin n → F) × Coin) := by
    simpa [equalSamples, unequalSamples, disagreements] using
      (Finset.card_filter_add_card_filter_not
        (fun s : (Fin n → F) × Coin => MvPolynomial.eval s.1 a = MvPolynomial.eval s.1 b)
        (s := Finset.univ))
  have eqProd : equalSamples.card = equalF.card * Fintype.card Coin := by
    rw [show equalSamples = equalF ×ˢ (Finset.univ : Finset Coin) by
      ext s
      simp [equalSamples, equalF]]
    simp
  have e := equal_values_card_bound n D a b distinct adeg bdeg
  have e' : equalSamples.card * Fintype.card F ≤ D * Fintype.card ((Fin n → F) × Coin) := by
    rw [eqProd, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_le_mul_right (Fintype.card Coin) e)
  change _ ≤ _ + unequalSamples.card * Fintype.card F
  conv_lhs => rw [← split, Nat.add_mul]
  exact Nat.add_le_add_right e' _

/-- A single hidden table entry forces a linear number of black-box queries
even for approximation to arbitrary admissible polynomial extensions. -/
theorem degree_slack_query_budget {F Coin : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Coin] (n D : ℕ)
    (base : MvPolynomial (Fin n) F) (other : Key → MvPolynomial (Fin n) F)
    (distinct : ∀ k, base ≠ other k) (baseDegree : base.totalDegree ≤ D)
    (otherDegree : ∀ k, (other k).totalDegree ≤ D)
    (trace : ((Fin n → F) × Coin) → List Key)
    (actualBase : ((Fin n → F) × Coin) → F)
    (actualOther : Key → ((Fin n → F) × Coin) → F)
    (error : ℕ)
    (stable : ∀ k s, k ∉ trace s → actualOther k s = actualBase s)
    (baseAccuracy : (disagreements (fun s => MvPolynomial.eval s.1 base) actualBase).card ≤ error)
    (otherAccuracy : ∀ k,
      (disagreements (fun s => MvPolynomial.eval s.1 (other k)) (actualOther k)).card ≤ error) :
    Fintype.card Key * Fintype.card ((Fin n → F) × Coin) * Fintype.card F ≤
      Fintype.card Key * (D * Fintype.card ((Fin n → F) × Coin)) +
        (2 * error * Fintype.card Key + (∑ s, (trace s).length)) *
          Fintype.card F := by
  classical
  let P := Fintype.card ((Fin n → F) × Coin)
  let Q := Fintype.card F
  let N := Fintype.card Key
  let reads := ∑ s, (trace s).length
  let delta := fun k => (disagreements
    (fun s : (Fin n → F) × Coin => MvPolynomial.eval s.1 base)
    (fun s => MvPolynomial.eval s.1 (other k))).card
  have all : (∑ k : Key, delta k) ≤ 2 * error * N + reads :=
    total_disagreements_le trace _ actualBase _ actualOther error
      stable baseAccuracy otherAccuracy
  change N * P * Q ≤ N * (D * P) + (2 * error * N + reads) * Q
  calc
    N * P * Q = ∑ _k : Key, P * Q := by simp [N, Nat.mul_assoc]
    _ ≤ ∑ k : Key, (D * P + delta k * Q) := by
      apply Finset.sum_le_sum
      intro k _
      exact sample_card_le_extension_agreement n D base (other k) (distinct k) baseDegree (otherDegree k)
    _ = N * (D * P) + (∑ k : Key, delta k) * Q := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      simp [N]
    _ ≤ N * (D * P) + (2 * error * N + reads) * Q :=
      Nat.add_le_add_left (Nat.mul_le_mul_right Q all) _

end PvsNP.ApproximateExtensionQueries

theorem solution {I F Coin : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F] [Fintype Coin]
    (n D : ℕ) (P : MvPolynomial (Fin n) F) (Q : I → MvPolynomial (Fin n) F)
    (distinct : ∀ i, P ≠ Q i) (degreeP : P.totalDegree ≤ D)
    (degreeQ : ∀ i, (Q i).totalDegree ≤ D)
    (queryList : ((Fin n → F) × Coin) → List I)
    (answerP : ((Fin n → F) × Coin) → F)
    (answerQ : I → ((Fin n → F) × Coin) → F)
    (errors : ℕ) (stable : ∀ i s, i ∉ queryList s → answerQ i s = answerP s) :
    let size := Fintype.card ((Fin n → F) × Coin)
    let alphabet := Fintype.card F
    let entries := Fintype.card I
    let disagreements := fun (f g : ((Fin n → F) × Coin) → F) =>
      by
        exact (@Finset.filter _ (fun s => f s ≠ g s) (fun _ => Classical.propDecidable _) Finset.univ).card
    disagreements (fun s => MvPolynomial.eval s.1 P) answerP ≤ errors →
    (∀ i, disagreements (fun s => MvPolynomial.eval s.1 (Q i)) (answerQ i) ≤ errors) →
    entries * size * alphabet ≤
      entries * (D * size) + (2 * errors * entries + ∑ s, (queryList s).length) * alphabet := by
  dsimp only
  intro hP hQ
  have align (f g : ((Fin n → F) × Coin) → F) :
      (PvsNP.ApproximateExtensionQueries.disagreements f g).card =
        (@Finset.filter _ (fun s => f s ≠ g s) (fun _ => Classical.propDecidable _) Finset.univ).card := by
    congr 1
    ext s
    simp [PvsNP.ApproximateExtensionQueries.disagreements]
  apply PvsNP.ApproximateExtensionQueries.degree_slack_query_budget
    n D P Q distinct degreeP degreeQ queryList answerP answerQ errors stable
  · rw [align]
    exact hP
  · intro i
    rw [align]
    exact hQ i
