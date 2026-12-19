-- Prove2me | solution 1 for P06_ClauseImplicationBridge
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:45:40.072752+00:00
-- url     : https://prove2.me/submissions/6cd1c652-c260-4434-aa4c-04bac8ebfdde

import Definitions.hex_51.hex_e5.Def_P06_ClauseImplicationBridgeModel

noncomputable section
open scoped BigOperators
open BalancedImplicationsLinearMass

namespace BalancedImplicationsLinearMass

/-- Every clause implication has its reverse-complementary implication,
including unit clauses. This is the local duality needed to reverse paths. -/
theorem clauseImplication_dual {n m : ℕ} (f : CNF n m)
    {s t : Literal n} (h : ClauseImplication f s t) :
    ClauseImplication f (oppositeLiteral t) (oppositeLiteral s) := by
  rcases h with ⟨j, hunit | hbinary⟩
  · refine ⟨j, Or.inl ⟨?_, ?_⟩⟩
    · simpa [hunit.2, oppositeLiteral] using hunit.1
    · simp [hunit.2, oppositeLiteral]
  · refine ⟨j, Or.inr ?_⟩
    rw [hbinary]
    ext l
    simp [oppositeLiteral, or_comm, or_left_comm, or_assoc]

 
theorem literalValue_opposite {n : ℕ} (l : Literal n) :
    literalValue (oppositeLiteral l) = 1 + literalValue l := by
  have h11 : (1 : Poly n) + 1 = 0 := by
    change MvPolynomial.C (1 : F2) + MvPolynomial.C (1 : F2) = 0
    rw [← map_add, show (1 : F2) + 1 = 0 by decide]
    simp
  rcases l with ⟨i, b⟩
  cases b <;> simp [oppositeLiteral, literalValue, h11, ← add_assoc]

/-- A binary clause `{a,b}` induces the implication `¬a → b`; this remains
valid when the literals use the same variable or opposite polarities. -/
theorem binaryClause_edge {n m : ℕ} (f : CNF n m) (j : Fin m)
    (a b : Literal n) (hab : a ≠ b) (hc : f j = {a, b}) :
    ∃ e : PathEdge n m, e.source = (a.1, !a.2) ∧ e.target = b ∧
      e.clause = j ∧ ¬ e.unit ∧ e.realizes f := by
  refine ⟨⟨oppositeLiteral a, b, j, false⟩, rfl, rfl, rfl, by simp, ?_⟩
  rw [PathEdge.realizes]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hc]
  rw [literalValue_opposite]
  change clauseViolation ({a, b} : Clause n) =
    (1 + literalValue a) * (1 + literalValue b)
  simp [clauseViolation, hab]

/-- Every nonempty clause of width at most two has an implication edge or a
unit edge. The empty clause is intentionally excluded: it has the direct IPS
certificate and is not an implication edge. -/
theorem smallClause_edge {n m : ℕ} (f : CNF n m) (j : Fin m)
    (hwidth : (f j).card ≤ 2) (hne : (f j).Nonempty) :
    ∃ e : PathEdge n m, e.clause = j ∧ e.realizes f := by
  classical
  have hc : 0 < (f j).card := Finset.card_pos.mpr hne
  by_cases hunit : (f j).card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hunit
    refine ⟨⟨oppositeLiteral a, a, j, true⟩, by simp [oppositeLiteral], ?_⟩
    rw [PathEdge.realizes]
    simp only [if_pos rfl]
    constructor
    · simp [oppositeLiteral]
    · rw [ha, literalValue_opposite]
      simp [clauseViolation]
  · have htwo : (f j).card = 2 := by omega
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp htwo
    obtain ⟨e, _, _, heclause, _, hr⟩ := binaryClause_edge f j a b hab hset
    exact ⟨e, heclause, hr⟩

end BalancedImplicationsLinearMass

theorem solution {n m : ℕ} (f : CNF n m) :
    (∀ s t : Literal n, ClauseImplication f s t →
      ClauseImplication f (oppositeLiteral t) (oppositeLiteral s)) ∧
    (∀ (j : Fin m) (a b : Literal n), a ≠ b → f j = {a, b} →
      ∃ e : PathEdge n m, e.source = oppositeLiteral a ∧ e.target = b ∧
        e.clause = j ∧ ¬ e.unit ∧ e.realizes f) ∧
    (∀ j : Fin m, (f j).card ≤ 2 → (f j).Nonempty →
      ∃ e : PathEdge n m, e.clause = j ∧ e.realizes f) := by
  exact ⟨fun _ _ h => clauseImplication_dual f h,
    fun j a b hab hc => binaryClause_edge f j a b hab hc,
    fun j hw hn => smallClause_edge f j hw hn⟩

#print axioms solution
