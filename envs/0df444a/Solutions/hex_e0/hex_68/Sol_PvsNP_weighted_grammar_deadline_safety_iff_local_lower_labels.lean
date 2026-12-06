-- Prove2me | solution 1 for PvsNP.weighted_grammar_deadline_safety_iff_local_lower_labels
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T22:00:31.317912+00:00
-- url     : https://prove2.me/submissions/091a578a-6e46-4dac-9fe7-9c8f789cb851

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.WeightedDerivationBarrier

/-- A grammar weighted by nonnegative tick counts. A production can
leave zero, one, or two recursive obligations. -/
structure Rules (Symbol : Type*) where
  leaf : Symbol → ℕ → Prop
  step : Symbol → Symbol → ℕ → Prop
  split : Symbol → Symbol → Symbol → ℕ → Prop

inductive Cost {Symbol : Type*} (g : Rules Symbol) : Symbol → ℕ → Prop
  | leaf {a weight} : g.leaf a weight → Cost g a weight
  | step {a b weight n} : g.step a b weight → Cost g b n → Cost g a (weight+n)
  | split {a b c weight n m} :
      g.split a b c weight → Cost g b n → Cost g c m → Cost g a (weight+n+m)

variable {Symbol : Type*}

/-- A certificate stores only one capped lower bound per nonterminal.
Its constraints are local to productions. -/
structure LowerCertificate (g : Rules Symbol) (cap : ℕ) (label : Symbol → ℕ) : Prop where
  capped : ∀ a, label a ≤ cap
  leaf : ∀ a w, g.leaf a w → label a ≤ w
  step : ∀ a b w, g.step a b w → label a ≤ w + label b
  split : ∀ a b c w, g.split a b c w → label a ≤ w + label b + label c

theorem lower_certificate_sound {g : Rules Symbol} {cap : ℕ} {label : Symbol → ℕ}
    (cert : LowerCertificate g cap label) {a : Symbol} {n : ℕ} (derivation : Cost g a n) :
    label a ≤ n := by
  induction derivation with
  | leaf rule => exact cert.leaf _ _ rule
  | step rule _ ih =>
    exact (cert.step _ _ _ rule).trans (Nat.add_le_add_left ih _)
  | split rule _ _ ih₁ ih₂ =>
    exact (cert.split _ _ _ _ rule).trans (Nat.add_le_add (Nat.add_le_add_left ih₁ _) ih₂)

/-- An unreachable symbol receives the cap. Reachable symbols receive their
minimum cost, capped at the requested number. -/
noncomputable def cappedMinimum (g : Rules Symbol) (cap : ℕ) (a : Symbol) : ℕ := by
  classical
  exact if found : ∃ n, Cost g a n then min cap (Nat.find found) else cap

theorem cappedMinimum_le_cap (g : Rules Symbol) (cap : ℕ) (a : Symbol) :
    cappedMinimum g cap a ≤ cap := by
  classical
  unfold cappedMinimum
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem cappedMinimum_lower (g : Rules Symbol) (cap : ℕ)
    {a : Symbol} {n : ℕ} (derivation : Cost g a n) : cappedMinimum g cap a ≤ n := by
  classical
  unfold cappedMinimum
  rw [dif_pos ⟨n, derivation⟩]
  exact (min_le_right _ _).trans (Nat.find_min' _ derivation)

theorem cappedMinimum_realized (g : Rules Symbol) (cap : ℕ) (a : Symbol)
    (below : cappedMinimum g cap a < cap) : Cost g a (cappedMinimum g cap a) := by
  classical
  unfold cappedMinimum at below ⊢
  split at below
  · rename_i found
    have less : Nat.find found < cap := by omega
    rw [dif_pos found, min_eq_right less.le]
    exact Nat.find_spec found
  · omega

theorem cappedMinimum_is_certificate (g : Rules Symbol) (cap : ℕ) :
    LowerCertificate g cap (cappedMinimum g cap) := by
  refine ⟨cappedMinimum_le_cap g cap, ?_, ?_, ?_⟩
  · intro a w rule
    exact cappedMinimum_lower g cap (.leaf rule)
  · intro a b w rule
    by_cases smaller : cappedMinimum g cap b < cap
    · exact cappedMinimum_lower g cap (.step rule (cappedMinimum_realized g cap b smaller))
    · have bound := cappedMinimum_le_cap g cap a
      omega
  · intro a b c w rule
    by_cases lessB : cappedMinimum g cap b < cap
    · by_cases lessC : cappedMinimum g cap c < cap
      · exact cappedMinimum_lower g cap
          (.split rule (cappedMinimum_realized g cap b lessB) (cappedMinimum_realized g cap c lessC))
      · have bound := cappedMinimum_le_cap g cap a
        omega
    · have bound := cappedMinimum_le_cap g cap a
      omega

theorem cappedMinimum_is_greatest_certificate {g : Rules Symbol} {cap : ℕ}
    {label : Symbol → ℕ} (cert : LowerCertificate g cap label) (a : Symbol) :
    label a ≤ cappedMinimum g cap a := by
  classical
  unfold cappedMinimum
  split
  · rename_i found
    exact le_min (cert.capped _) (lower_certificate_sound cert (Nat.find_spec found))
  · exact cert.capped _

/-- Excluding all derivations by the binary deadline is equivalent to
having a valid local label above the deadline at the starting symbol. -/
theorem deadline_safety_iff_lower_certificate (g : Rules Symbol) (start : Symbol)
    (deadline : ℕ) :
    (¬ ∃ n ≤ deadline, Cost g start n) ↔
      ∃ label, LowerCertificate g (deadline+1) label ∧ label start = deadline+1 := by
  constructor
  · intro safe
    let cap := deadline+1
    let label := cappedMinimum g cap
    refine ⟨label, cappedMinimum_is_certificate g cap, ?_⟩
    by_contra! unequal
    have leCap := cappedMinimum_le_cap g cap start
    have below : label start < cap := lt_of_le_of_ne leCap unequal
    have reaches := cappedMinimum_realized g cap start below
    exact safe ⟨label start, Nat.le_of_lt_succ below, reaches⟩
  · rintro ⟨label, cert, threshold⟩ ⟨n, early, reaches⟩
    have lower := lower_certificate_sound cert reaches
    omega


end PvsNP.WeightedDerivationBarrier

theorem solution {Symbol : Type} (leaf : Symbol → ℕ → Prop)
    (step : Symbol → Symbol → ℕ → Prop) (split : Symbol → Symbol → Symbol → ℕ → Prop)
    (cost : Symbol → ℕ → Prop) (start : Symbol) (deadline : ℕ) :
    let closed := fun cost : Symbol → ℕ → Prop =>
      (∀ a w, leaf a w → cost a w) ∧
      (∀ a b w n, step a b w → cost b n → cost a (w+n)) ∧
      (∀ a b c w n m, split a b c w → cost b n → cost c m → cost a (w+n+m))
    closed cost →
    (∀ r, closed r → ∀ a n, cost a n → r a n) →
    ((¬ ∃ n ≤ deadline, cost start n) ↔ ∃ label : Symbol → ℕ,
      (∀ a, label a ≤ deadline+1) ∧ label start = deadline+1 ∧
      (∀ a w, leaf a w → label a ≤ w) ∧
      (∀ a b w, step a b w → label a ≤ w + label b) ∧
      (∀ a b c w, split a b c w → label a ≤ w + label b + label c)) := by
  dsimp only
  intro closure least
  let grammar : PvsNP.WeightedDerivationBarrier.Rules Symbol := ⟨leaf, step, split⟩
  have corres (a : Symbol) (n : ℕ) : cost a n ↔ PvsNP.WeightedDerivationBarrier.Cost grammar a n := by
    constructor
    · exact least _ ⟨fun _ _ h => .leaf h,
        fun _ _ _ _ rule child => .step rule child,
        fun _ _ _ _ _ _ rule left right => .split rule left right⟩ a n
    · intro derivation
      induction derivation with
      | leaf rule => exact closure.1 _ _ rule
      | step rule _ ih => exact closure.2.1 _ _ _ _ rule ih
      | split rule _ _ ih1 ih2 => exact closure.2.2 _ _ _ _ _ _ rule ih1 ih2
  simp_rw [corres]
  rw [PvsNP.WeightedDerivationBarrier.deadline_safety_iff_lower_certificate grammar start deadline]
  constructor
  · rintro ⟨label, proof, atStart⟩
    exact ⟨label, proof.capped, atStart, proof.leaf, proof.step, proof.split⟩
  · rintro ⟨label, capped, atStart, hLeaf, hStep, hSplit⟩
    exact ⟨label, ⟨capped, hLeaf, hStep, hSplit⟩, atStart⟩
