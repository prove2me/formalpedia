-- Prove2me | solution 1 for P06_ClauseWalkUnitCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:18:26.073001+00:00
-- url     : https://prove2.me/submissions/8b6a59d3-15e5-4046-abf5-e87516b70819

import Definitions.hex_f2.hex_4d.Def_P06_IndependentWalkUnitCertificateModel
import Theorems.hex_cd.hex_69.Thm_P06_ClauseImplicationBridge
import Theorems.hex_00.hex_80.Thm_P06_UnitConflictBalancedCertificate

noncomputable section
open BalancedImplicationsLinearMass P06IndependentWalkUnitCertificate

private theorem opposite_involutive {n : ℕ} (l : Literal n) :
    oppositeLiteral (oppositeLiteral l) = l := by
  rcases l with ⟨i, b⟩
  simp [oppositeLiteral]

private theorem literalValue_complement {n : ℕ} (l : Literal n) :
    literalValue (oppositeLiteral l) = 1 + literalValue l := by
  have h11 : (1 : Poly n) + 1 = 0 := by
    change MvPolynomial.C (1 : F2) + MvPolynomial.C (1 : F2) = 0
    rw [← map_add, show (1 : F2) + 1 = 0 by decide]
    simp
  rcases l with ⟨i, b⟩
  cases b <;> simp [oppositeLiteral, literalValue, h11, ← add_assoc]

private theorem unit_edge {n m : ℕ} (f : CNF n m) (j : Fin m) (t : Literal n)
    (hj : f j = {t}) :
    ∃ e : PathEdge n m, e.source = oppositeLiteral t ∧ e.target = t ∧ e.realizes f := by
  refine ⟨⟨oppositeLiteral t, t, j, true⟩, rfl, rfl, ?_⟩
  simp only [PathEdge.realizes, if_pos rfl]
  constructor
  · simp [oppositeLiteral]
  · rw [hj, literalValue_complement]
    simp [clauseViolation]

private theorem implication_realizes {n m : ℕ} (f : CNF n m)
    (s t : Literal n) (h : ClauseImplication f s t) :
    ∃ e : PathEdge n m, e.source = s ∧ e.target = t ∧ e.realizes f := by
  rcases h with ⟨j, hunit | hbinary⟩
  · rcases hunit with ⟨hj, hs⟩
    subst s
    exact unit_edge f j t hj
  · by_cases heq : oppositeLiteral s = t
    · have hs : s = oppositeLiteral t := by
        calc
          s = oppositeLiteral (oppositeLiteral s) := (opposite_involutive s).symm
          _ = oppositeLiteral t := by rw [heq]
      have hj : f j = {t} := by simpa [heq] using hbinary
      subst s
      exact unit_edge f j t hj
    · obtain ⟨e, hsource, htarget, _, _, hrealizes⟩ :=
        (P06_ClauseImplicationBridge f).2.1 j (oppositeLiteral s) t heq hbinary
      refine ⟨e, ?_, htarget, hrealizes⟩
      simpa [opposite_involutive] using hsource

private theorem realizeClausePath {n m : ℕ} (f : CNF n m) :
    (∀ s t : Literal n, ClauseImplication f s t →
      ∃ e : PathEdge n m, e.source = s ∧ e.target = t ∧ e.realizes f) ∧
    (∀ (ℓ : ℕ) (vertex : Fin (ℓ + 1) → Literal n),
      PathUsesClauseImplications f vertex →
      ∃ p : ImplicationPath n m ℓ, p.formula = f ∧ p.vertex = vertex) := by
  refine ⟨fun s t h => implication_realizes f s t h, ?_⟩
  intro ℓ vertex hv
  let edgeProof : ∀ i : Fin ℓ, ∃ e : PathEdge n m,
      e.source = vertex (Fin.castSucc i) ∧ e.target = vertex i.succ ∧ e.realizes f :=
    fun i => implication_realizes f _ _ (hv i)
  let edge : Fin ℓ → PathEdge n m := fun i => (edgeProof i).choose
  refine ⟨⟨f, vertex, edge, ?_, ?_⟩, rfl, rfl⟩
  · intro i
    exact ⟨(edgeProof i).choose_spec.1, (edgeProof i).choose_spec.2.1⟩
  · intro i
    exact (edgeProof i).choose_spec.2.2


theorem solution : P06IndependentWalkUnitCertificate.CertificateStatement := by
  obtain ⟨C, hcert⟩ := P06_UnitConflictBalancedCertificate
  refine ⟨C, ?_⟩
  intro n m L f l vertex j hwalk hstart hend hpositive hinjective hunit hwidth
  obtain ⟨p, hpformula, hpvertex⟩ := (realizeClausePath f).2 L vertex hwalk
  have hpstart : p.vertex 0 = l := by rw [hpvertex]; exact hstart
  have hpend : p.vertex (Fin.last L) = SignatureBalancedUnitBridge.oppositeLiteral l := by
    rw [hpvertex]
    simpa [SignatureBalancedUnitBridge.oppositeLiteral, oppositeLiteral] using hend
  have hpinjective : Function.Injective p.vertex := by rw [hpvertex]; exact hinjective
  exact hcert f l p j hpformula hpstart hpend hpositive hpinjective hunit hwidth

#print axioms solution
