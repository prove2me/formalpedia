-- Prove2me | solution 1 for P06_ActualMycielskiSlotStepResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:28:58.489356+00:00
-- url     : https://prove2.me/submissions/309232be-e7ed-4af5-8c3d-eb85b8269b14

import Definitions.hex_47.hex_a2.Def_P06_ActualMycielskiSlotStepModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace P06ActualMycielskiSlotStep

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P) (MvPolynomial.C_injective Nat (ZMod 2)) 2

private theorem row_telescope (s : P) (ys : List P) :
    rowH s ys + rowJ ys = (1 + s) * rowK s ys := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction ys with
  | nil =>
      simp [rowH, rowJ, rowK]
      rw [← two_mul (1 : P), htwo]
      simp
  | cons y ys ih =>
      change (1 + s * y) * rowH s ys + (1 + y) * rowJ ys =
        (1 + s) * (y * rowJ ys + (1 + s * y) * rowK s ys)
      have ih' : rowH s ys = (1 + s) * rowK s ys + rowJ ys := by
        calc
          rowH s ys = rowH s ys + rowJ ys + rowJ ys := by
            ring_nf
            rw [htwo]
            simp
          _ = (1 + s) * rowK s ys + rowJ ys := by rw [ih]
      rw [ih']
      ring_nf
      rw [htwo]
      simp

private theorem recolor_coverage (x s y : P) :
    1 + recolor x s y = (1 + x) * (1 + s * y) := by
  unfold recolor
  ring_nf

private theorem row_coverage_native (guard w s F : P) (ys : List P) (t : P) :
    rowCoverageLift guard w s F (rowK s ys) (rowJ ys) ((1 + s) * F)
      ((1 + t) * rowJ ys) (w * t) = (guard * w) * F * rowH s ys := by
  unfold rowCoverageLift
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  have htel := row_telescope s ys
  have hH : rowH s ys = (1 + s) * rowK s ys + rowJ ys := by
    calc
      rowH s ys = rowH s ys + rowJ ys + rowJ ys := by
        ring_nf
        rw [htwo]
        simp
      _ = (1 + s) * rowK s ys + rowJ ys := by rw [htel]
  rw [hH]
  ring_nf
  rw [htwo]
  simp

private theorem edge_native (x s y x' s' y' : P) :
    edgeLift (x * x') (y * x') (x * y') (s * s') x y x' y' s s' =
      recolor x s y * recolor x' s' y' := by
  unfold edgeLift recolor
  ring

private theorem rowOld_eq_factors (s : P) (pairs : List (P × P)) :
    rowOld s pairs = rowBase pairs * rowShadowProduct s pairs := by
  induction pairs with
  | nil => simp [rowOld, rowBase, rowShadowProduct, rowH]
  | cons p ps ih =>
      change (1 + recolor p.1 s p.2) * rowOld s ps =
        ((1 + p.1) * rowBase ps) * ((1 + s * p.2) * rowShadowProduct s ps)
      rw [recolor_coverage, ih]
      ring

private theorem guard_identity (q : Nat) (w : Nat → P) :
    apexCoverage q w + guardSum q w = 1 := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction q with
  | zero => simp [apexCoverage, guardSum]
  | succ q ih =>
      have hguard : guardSum (q + 1) w = guardSum q w + apexGuard w q := by
        unfold guardSum
        rw [Finset.sum_range_succ]
      rw [apexCoverage, Finset.prod_range_succ, hguard]
      calc
        apexCoverage q w * (1 + w q) + (guardSum q w + apexGuard w q) =
            (apexCoverage q w + guardSum q w) +
              apexCoverage q w * w q + w q * apexCoverage q w := by
                simp [apexGuard, guardPrefix, apexCoverage]
                ring
        _ = 1 + apexCoverage q w * w q + w q * apexCoverage q w := by rw [ih]
        _ = 1 := by
          ring_nf
          rw [htwo]
          simp

private theorem clauseLift_native {V E : Type} [Fintype V] [Fintype E] {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (pref : Nat → P) (hPrefix : ∀ a, pref a = guardPrefix w a) :
    ∀ a (i : Slot V E q),
      newClauseLift q w x y left right pref a i =
        apexGuard w a * oldClause q x y left right a i := by
  intro a i
  cases i with
  | inl v =>
      change rowCoverageSourceLift (pref a) (w a) (x v a)
          (rowPairs q x y a v) (y v a) =
        apexGuard w a * rowOld (x v a) (rowPairs q x y a v)
      rw [hPrefix a, rowOld_eq_factors]
      calc
        rowCoverageSourceLift (guardPrefix w a) (w a) (x v a)
            (rowPairs q x y a v) (y v a) =
            (guardPrefix w a * w a) * rowBase (rowPairs q x y a v) *
              rowH (x v a) ((rowPairs q x y a v).map Prod.snd) := by
                exact row_coverage_native (guardPrefix w a) (w a) (x v a)
                  (rowBase (rowPairs q x y a v))
                  ((rowPairs q x y a v).map Prod.snd) (y v a)
        _ = apexGuard w a *
            (rowBase (rowPairs q x y a v) *
              rowShadowProduct (x v a) (rowPairs q x y a v)) := by
                simp [apexGuard, rowShadowProduct]
                ring
  | inr ec =>
      rcases ec with ⟨e, c⟩
      change apexGuard w a *
          edgeLift
            (x (left e) (skipColor a c) * x (right e) (skipColor a c))
            (y (left e) (skipColor a c) * x (right e) (skipColor a c))
            (x (left e) (skipColor a c) * y (right e) (skipColor a c))
            (x (left e) a * x (right e) a)
            (x (left e) (skipColor a c)) (y (left e) (skipColor a c))
            (x (right e) (skipColor a c)) (y (right e) (skipColor a c))
            (x (left e) a) (x (right e) a) =
          apexGuard w a *
            (recolor (x (left e) (skipColor a c)) (x (left e) a)
                (y (left e) (skipColor a c)) *
             recolor (x (right e) (skipColor a c)) (x (right e) a)
                (y (right e) (skipColor a c)))
      rw [edge_native]

private theorem clauseLift_zero {V E : Type} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (pref : Nat → P) (a : Nat) (i : Slot V E q) :
    zeroClauseLift q w x y left right pref a i = 0 := by
  cases i <;> simp [zeroClauseLift, rowCoverageLift, edgeLift]

private theorem guarded_reuse {q : Nat} {ι : Type} [Fintype ι]
    (w : Nat → P) (Q oldSlot nativeLift zeroLift : Nat → ι → P)
    (oldCertificate : ∀ a ∈ Finset.range q,
      (∑ i : ι, Q a i * oldSlot a i) = 1)
    (liftNative : ∀ a ∈ Finset.range q, ∀ i,
      nativeLift a i = apexGuard w a * oldSlot a i)
    (liftZero : ∀ a ∈ Finset.range q, ∀ i, zeroLift a i = 0) :
    composedCertificate (q := q) (apexCoverage q w) Q nativeLift = 1 ∧
    composedCertificate (q := q) 0 Q zeroLift = 0 := by
  constructor
  · have hrow : ∀ a ∈ Finset.range q,
        (∑ i : ι, Q a i * nativeLift a i) = apexGuard w a := by
      intro a ha
      calc
        (∑ i : ι, Q a i * nativeLift a i) =
            ∑ i : ι, Q a i * (apexGuard w a * oldSlot a i) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [liftNative a ha i]
        _ = apexGuard w a * (∑ i : ι, Q a i * oldSlot a i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = apexGuard w a := by rw [oldCertificate a ha]; simp
    have hsum :
        (∑ a ∈ Finset.range q, ∑ i : ι, Q a i * nativeLift a i) =
          guardSum q w := by
      unfold guardSum
      apply Finset.sum_congr rfl
      intro a ha
      exact hrow a ha
    calc
      composedCertificate (q := q) (apexCoverage q w) Q nativeLift =
          apexCoverage q w + guardSum q w := by
            unfold composedCertificate
            rw [hsum]
      _ = 1 := guard_identity q w
  · unfold composedCertificate
    simp only [zero_add]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro i hi
    rw [liftZero a ha i]
    simp

end P06ActualMycielskiSlotStep

section RootSolution
open P06ActualMycielskiSlotStep

/-- One actual finite-index Mycielski slot step. -/
theorem solution {q : Nat} {V E : Type} [Fintype V] [Fintype E]
    (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (Q : Nat → Slot V E q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q, Q a i * oldClause q x y left right a i) = 1) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w) Q
        (newClauseLift q w x y left right (guardPrefix w)) = 1 ∧
       composedCertificate (q := q + 1) 0 Q
         (zeroClauseLift q w x y left right (guardPrefix w)) = 0) := by
  have hNative : ∀ a ∈ Finset.range (q + 1), ∀ i : Slot V E q,
      newClauseLift q w x y left right (guardPrefix w) a i =
        apexGuard w a * oldClause q x y left right a i := by
    intro a ha i
    exact clauseLift_native w x y left right (guardPrefix w) (fun _ => rfl) a i
  have hZero : ∀ a ∈ Finset.range (q + 1), ∀ i : Slot V E q,
      zeroClauseLift q w x y left right (guardPrefix w) a i = 0 := by
    intro a ha i
    exact clauseLift_zero w x y left right (guardPrefix w) a i
  exact ⟨guard_identity (q + 1) w,
    guarded_reuse w Q (oldClause q x y left right)
      (newClauseLift q w x y left right (guardPrefix w))
      (zeroClauseLift q w x y left right (guardPrefix w))
      oldCertificate hNative hZero⟩

end RootSolution
#check _root_.solution
#print axioms _root_.solution
end
