-- Prove2me | solution 1 for P06_OddCycleTwoColorIPSCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:32:21.984971+00:00
-- url     : https://prove2.me/submissions/4f502c7d-c38f-4b75-b29d-7dc95acbbe03

import Definitions.hex_22.hex_40.Def_P06_OddCycleCertificateModel

namespace Mycielski
noncomputable section

theorem odd_cycle_sum {R : Type} [CommRing R] [CharP R 2]
    (n : ℕ) (hn : Odd n) (e : Equiv.Perm (Fin n)) (x : Fin n → R) :
    (∑ i : Fin n, (1 + x i + x (e i))) = 1 := by
  classical
  rcases hn with ⟨k, rfl⟩
  calc
    (∑ i : Fin (2 * k + 1), (1 + x i + x (e i)))
        = (∑ _i : Fin (2 * k + 1), (1 : R)) +
          (∑ i : Fin (2 * k + 1), x i) +
          (∑ i : Fin (2 * k + 1), x (e i)) := by
            simp only [Finset.sum_add_distrib]
    _ = (2 * k + 1 : R) +
          (∑ i : Fin (2 * k + 1), x i) +
          (∑ i : Fin (2 * k + 1), x i) := by
            rw [Equiv.sum_comp e x]
            simp
    _ = 1 := by
      have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
      ring_nf
      rw [htwo]
      simp

theorem oddRow_actual {R : Type} [CommRing R] [CharP R 2] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (x y : Fin n → R) (i : Fin n) :
    oddRowLift e x y
      (fun j => (1 + x j) * (1 + y j))
      (fun j => x j * x (e j))
      (fun j => y j * y (e j)) i = 1 + x i + y i := by
  unfold oddRowLift
  ring_nf
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [htwo]
  simp

theorem oddEdge_actual {R : Type} [CommRing R] [CharP R 2] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (x y : Fin n → R) (i : Fin n) :
    oddEdgeLift e x y
      (fun j => x j * x (e j))
      (fun j => y j * y (e j))
      (oddRowLift e x y
        (fun j => (1 + x j) * (1 + y j))
        (fun j => x j * x (e j))
        (fun j => y j * y (e j))) i = 1 + x i + x (e i) := by
  unfold oddEdgeLift
  rw [oddRow_actual, oddRow_actual]
  ring_nf
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [htwo]
  simp

/-- Summing actual odd-cycle edge lifts gives the constant-one certificate. -/
theorem odd_cycle_certificate {R : Type} [CommRing R] [CharP R 2]
    {n : ℕ} (hn : Odd n) (e : Equiv.Perm (Fin n)) (x y : Fin n → R) :
    (∑ i : Fin n,
      oddEdgeLift e x y
        (fun j => x j * x (e j))
        (fun j => y j * y (e j))
        (oddRowLift e x y
          (fun j => (1 + x j) * (1 + y j))
          (fun j => x j * x (e j))
          (fun j => y j * y (e j))) i) = 1 := by
  simp_rw [oddEdge_actual]
  exact odd_cycle_sum n hn e x


/-- Assigning zero to each independent coverage/edge source makes the complete
    odd-cycle lift identically zero, for every commutative coefficient ring. -/
theorem odd_cycle_certificate_zero {R : Type} [CommRing R] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (x y : Fin n → R) :
    (∑ i : Fin n,
      oddEdgeLift e x y
        (fun _ => 0)
        (fun _ => 0)
        (oddRowLift e x y (fun _ => 0) (fun _ => 0) (fun _ => 0)) i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [oddEdgeLift, oddRowLift]

lemma polynomial_degree_add_le {n : ℕ} (p q : CyclePoly n) (d : ℕ)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

lemma polynomial_degree_mul_le {n : ℕ} (p q : CyclePoly n)
    (a b : ℕ) (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p * q).totalDegree ≤ a + b :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

lemma polyVertexX_degree {n : ℕ} (i : Fin n) :
    (polyVertexX i).totalDegree ≤ 1 := by
  simp [polyVertexX]

lemma polyVertexY_degree {n : ℕ} (i : Fin n) :
    (polyVertexY i).totalDegree ≤ 1 := by
  simp [polyVertexY]

lemma polyCoverage_degree {n : ℕ} (i : Fin n) :
    (polyCoverageSlot i).totalDegree ≤ 1 := by
  simp [polyCoverageSlot]

lemma polyEdgeX_degree {n : ℕ} (i : Fin n) :
    (polyEdgeXSlot i).totalDegree ≤ 1 := by
  simp [polyEdgeXSlot]

lemma polyEdgeY_degree {n : ℕ} (i : Fin n) :
    (polyEdgeYSlot i).totalDegree ≤ 1 := by
  simp [polyEdgeYSlot]

lemma polyOnePlusX_degree {n : ℕ} (i : Fin n) :
    (1 + polyVertexX i).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) (polyVertexX_degree i))

lemma sourceRow_degree {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (oddRowLift e polyVertexX polyVertexY
      polyCoverageSlot polyEdgeXSlot polyEdgeYSlot i).totalDegree ≤ 3 := by
  have hxy := polynomial_degree_mul_le (polyVertexX i) (polyVertexY i) 1 1
    (polyVertexX_degree i) (polyVertexY_degree i)
  have hxyA := polynomial_degree_mul_le
    ((polyVertexX i) * (polyVertexY i)) (polyCoverageSlot (e i)) 2 1 hxy
    (polyCoverage_degree (e i))
  have hyEx := polynomial_degree_mul_le (polyVertexY i) (polyEdgeXSlot i) 1 1
    (polyVertexY_degree i) (polyEdgeX_degree i)
  have hxEy := polynomial_degree_mul_le (polyVertexX i) (polyEdgeYSlot i) 1 1
    (polyVertexX_degree i) (polyEdgeY_degree i)
  have hyy := polynomial_degree_mul_le (polyVertexY i) (polyVertexY (e i)) 1 1
    (polyVertexY_degree i) (polyVertexY_degree (e i))
  have hyyEx := polynomial_degree_mul_le
    ((polyVertexY i) * (polyVertexY (e i))) (polyEdgeXSlot i) 2 1 hyy
    (polyEdgeX_degree i)
  have hA : (polyCoverageSlot i).totalDegree ≤ 3 := by
    exact (polyCoverage_degree i).trans (by omega)
  have h1 : ((polyVertexX i * polyVertexY i) * polyCoverageSlot (e i)).totalDegree ≤ 3 :=
    hxyA.trans (by omega)
  have h2 : (polyVertexY i * polyEdgeXSlot i).totalDegree ≤ 3 :=
    hyEx.trans (by omega)
  have h3 : (polyVertexX i * polyEdgeYSlot i).totalDegree ≤ 3 :=
    hxEy.trans (by omega)
  have h4 : ((polyVertexY i * polyVertexY (e i)) * polyEdgeXSlot i).totalDegree ≤ 3 :=
    hyyEx.trans (by omega)
  have h01 := polynomial_degree_add_le (polyCoverageSlot i)
    ((polyVertexX i * polyVertexY i) * polyCoverageSlot (e i)) 3 hA h1
  have h012 := polynomial_degree_add_le
    (polyCoverageSlot i + (polyVertexX i * polyVertexY i) * polyCoverageSlot (e i))
    (polyVertexY i * polyEdgeXSlot i) 3 h01 h2
  have h0123 := polynomial_degree_add_le
    ((polyCoverageSlot i + (polyVertexX i * polyVertexY i) *
      polyCoverageSlot (e i)) + polyVertexY i * polyEdgeXSlot i)
    (polyVertexX i * polyEdgeYSlot i) 3 h012 h3
  unfold oddRowLift
  exact polynomial_degree_add_le
    (((polyCoverageSlot i + (polyVertexX i * polyVertexY i) *
      polyCoverageSlot (e i)) + polyVertexY i * polyEdgeXSlot i) +
      polyVertexX i * polyEdgeYSlot i)
    ((polyVertexY i * polyVertexY (e i)) * polyEdgeXSlot i) 3 h0123 h4


lemma sourceEdge_degree {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (oddEdgeLift e polyVertexX polyVertexY
      polyEdgeXSlot polyEdgeYSlot
      (oddRowLift e polyVertexX polyVertexY
        polyCoverageSlot polyEdgeXSlot polyEdgeYSlot) i).totalDegree ≤ 4 := by
  have hEx : (polyEdgeXSlot i).totalDegree ≤ 4 :=
    (polyEdgeX_degree i).trans (by omega)
  have hEy : (polyEdgeYSlot i).totalDegree ≤ 4 :=
    (polyEdgeY_degree i).trans (by omega)
  have hrow := sourceRow_degree e i
  have hrowY := polynomial_degree_mul_le
    (oddRowLift e polyVertexX polyVertexY polyCoverageSlot polyEdgeXSlot polyEdgeYSlot i)
    (polyVertexY (e i)) 3 1 hrow (polyVertexY_degree (e i))
  have hfactor := polyOnePlusX_degree i
  have hrowNext := sourceRow_degree e (e i)
  have hfactorRow := polynomial_degree_mul_le
    (1 + polyVertexX i)
    (oddRowLift e polyVertexX polyVertexY polyCoverageSlot polyEdgeXSlot polyEdgeYSlot (e i))
    1 3 hfactor hrowNext
  have h01 := polynomial_degree_add_le (polyEdgeXSlot i) (polyEdgeYSlot i) 4 hEx hEy
  have h012 := polynomial_degree_add_le
    (polyEdgeXSlot i + polyEdgeYSlot i)
    (oddRowLift e polyVertexX polyVertexY polyCoverageSlot polyEdgeXSlot polyEdgeYSlot i *
      polyVertexY (e i)) 4 h01 (hrowY.trans (by omega))
  unfold oddEdgeLift
  exact polynomial_degree_add_le
    ((polyEdgeXSlot i + polyEdgeYSlot i) +
      oddRowLift e polyVertexX polyVertexY polyCoverageSlot polyEdgeXSlot polyEdgeYSlot i *
        polyVertexY (e i))
    ((1 + polyVertexX i) *
      oddRowLift e polyVertexX polyVertexY polyCoverageSlot polyEdgeXSlot polyEdgeYSlot (e i))
    4 h012 hfactorRow


theorem sourceCertificate_totalDegree_le_four {n : ℕ}
    (e : Equiv.Perm (Fin n)) :
    (sourceCertificate e).totalDegree ≤ 4 := by
  unfold sourceCertificate
  exact MvPolynomial.totalDegree_finsetSum_le
    (fun i hi => sourceEdge_degree e i)


theorem sourceCertificate_zero_slots {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (sourceCertificate e).eval₂ (algebraMap (ZMod 2) (CyclePoly n))
      zeroSourceValuation = 0 := by
  simp [sourceCertificate, zeroSourceValuation, polyVertexX, polyVertexY,
    polyCoverageSlot, polyEdgeXSlot, polyEdgeYSlot, oddEdgeLift, oddRowLift]

/-- Substituting native coverage and same-color edge polynomials in the independent
    source variables yields the constant-one polynomial. -/
theorem sourceCertificate_native_slots {n : ℕ} (hn : Odd n)
    (e : Equiv.Perm (Fin n)) :
    (sourceCertificate e).eval₂ (algebraMap (ZMod 2) (CyclePoly n))
      (nativeSourceValuation e) = 1 := by
  letI : CharP (CyclePoly n) 2 :=
    charP_of_injective_algebraMap
      (R := ZMod 2) (A := CyclePoly n)
      (MvPolynomial.C_injective (SlotVar n) (ZMod 2)) 2
  simpa [sourceCertificate, nativeSourceValuation, polyVertexX, polyVertexY,
    polyCoverageSlot, polyEdgeXSlot, polyEdgeYSlot, oddEdgeLift, oddRowLift,
    MvPolynomial.eval₂_X] using
      odd_cycle_certificate hn e polyVertexX polyVertexY


end
end Mycielski

theorem solution (n : ℕ)
    (e : Equiv.Perm (Fin n)) (hn : Odd n) :
    (Mycielski.sourceCertificate e).eval₂
      (algebraMap (ZMod 2) (Mycielski.CyclePoly n))
      Mycielski.zeroSourceValuation = 0 ∧
    (Mycielski.sourceCertificate e).eval₂
      (algebraMap (ZMod 2) (Mycielski.CyclePoly n))
      (Mycielski.nativeSourceValuation e) = 1 ∧
    (Mycielski.sourceCertificate e).totalDegree ≤ 4 := by
  exact ⟨Mycielski.sourceCertificate_zero_slots e,
    Mycielski.sourceCertificate_native_slots hn e,
    Mycielski.sourceCertificate_totalDegree_le_four e⟩

#print axioms solution
