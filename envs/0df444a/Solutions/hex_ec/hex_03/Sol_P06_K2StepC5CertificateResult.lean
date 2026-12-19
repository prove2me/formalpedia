-- Prove2me | solution 1 for P06_K2StepC5CertificateResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T02:06:12.559892+00:00
-- url     : https://prove2.me/submissions/608429ad-bcf5-4888-a87a-27b618c791fd

import Definitions.hex_78.hex_2b.Def_P06_K2MycielskiStepModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

noncomputable section
namespace P06MycielskiUnconditionalStep

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P) (MvPolynomial.C_injective Nat (ZMod 2)) 2

theorem row_telescope (s : P) (ys : List P) :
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

theorem recolor_coverage (x s y : P) :
    1 + recolor x s y = (1 + x) * (1 + s * y) := by
  unfold recolor
  ring_nf

theorem row_coverage_native (guard w s F : P) (ys : List P) (t : P) :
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

theorem edge_native (x s y x' s' y' : P) :
    edgeLift (x * x') (y * x') (x * y') (s * s') x y x' y' s s' =
      recolor x s y * recolor x' s' y' := by
  unfold edgeLift recolor
  ring

theorem rowOld_eq_factors (s : P) (pairs : List (P × P)) :
    rowOld s pairs = rowBase pairs * rowShadowProduct s pairs := by
  induction pairs with
  | nil => simp [rowOld, rowBase, rowShadowProduct, rowH]
  | cons p ps ih =>
      change (1 + recolor p.1 s p.2) * rowOld s ps =
        ((1 + p.1) * rowBase ps) * ((1 + s * p.2) * rowShadowProduct s ps)
      rw [recolor_coverage, ih]
      ring

theorem clauseLift_native {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Nat) (i : Slot G q) :
    newClauseLift q w x y a i = apexGuard w a * oldClause q x y a i := by
  cases i with
  | inl v =>
      change rowCoverageSourceLift (guardPrefix w a) (w a) (x v a)
          (rowPairs q x y a v) (y v a) =
        apexGuard w a * rowOld (x v a) (rowPairs q x y a v)
      rw [rowOld_eq_factors]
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
            (x e.1.1 (skipColor a c) * x e.1.2 (skipColor a c))
            (y e.1.1 (skipColor a c) * x e.1.2 (skipColor a c))
            (x e.1.1 (skipColor a c) * y e.1.2 (skipColor a c))
            (x e.1.1 a * x e.1.2 a)
            (x e.1.1 (skipColor a c)) (y e.1.1 (skipColor a c))
            (x e.1.2 (skipColor a c)) (y e.1.2 (skipColor a c))
            (x e.1.1 a) (x e.1.2 a) =
        apexGuard w a *
          (recolor (x e.1.1 (skipColor a c)) (x e.1.1 a)
              (y e.1.1 (skipColor a c)) *
           recolor (x e.1.2 (skipColor a c)) (x e.1.2 a)
              (y e.1.2 (skipColor a c)))
      rw [edge_native]

theorem clauseLift_zero {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Nat) (i : Slot G q) :
    zeroClauseLift (q := q) w x y a i = 0 := by
  cases i <;> simp [zeroClauseLift, rowCoverageLift, edgeLift]

theorem apex_partition (q : Nat) (w : Nat → P) :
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
        apexCoverage q w * (1 + w q) +
            (guardSum q w + apexGuard w q) =
            (apexCoverage q w + guardSum q w) +
              apexCoverage q w * w q + w q * apexCoverage q w := by
                simp [apexGuard, guardPrefix, apexCoverage]
                ring
        _ = 1 + apexCoverage q w * w q + w q * apexCoverage q w := by rw [ih]
        _ = 1 := by
          ring_nf
          rw [htwo]
          simp

theorem unconditional_slot_step {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P)
    (x y : V → Nat → P) (Q : Nat → Slot G q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q a i * oldClause q x y a i) = 1) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
        Q (newClauseLift q w x y) = 1 ∧
       composedCertificate (q := q + 1) 0 Q (zeroClauseLift (q := q) w x y) = 0) := by
  have hNative : ∀ a ∈ Finset.range (q + 1), ∀ i : Slot G q,
      newClauseLift q w x y a i = apexGuard w a * oldClause q x y a i := by
    intro a ha i
    exact clauseLift_native w x y a i
  have hZero : ∀ a ∈ Finset.range (q + 1), ∀ i : Slot G q,
      zeroClauseLift (q := q) w x y a i = 0 := by
    intro a ha i
    exact clauseLift_zero w x y a i
  have hrow : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q a i * newClauseLift q w x y a i) = apexGuard w a := by
    intro a ha
    calc
      (∑ i : Slot G q, Q a i * newClauseLift q w x y a i) =
          ∑ i : Slot G q, Q a i * (apexGuard w a * oldClause q x y a i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hNative a ha i]
      _ = apexGuard w a *
          (∑ i : Slot G q, Q a i * oldClause q x y a i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = apexGuard w a := by rw [oldCertificate a ha]; simp
  have hsum :
      (∑ a ∈ Finset.range (q + 1),
        ∑ i : Slot G q, Q a i * newClauseLift q w x y a i) =
        guardSum (q + 1) w := by
    unfold guardSum
    apply Finset.sum_congr rfl
    intro a ha
    exact hrow a ha
  constructor
  · exact apex_partition (q + 1) w
  constructor
  · calc
      composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
          Q (newClauseLift q w x y) =
          apexCoverage (q + 1) w + guardSum (q + 1) w := by
            unfold composedCertificate
            rw [hsum]
      _ = 1 := apex_partition (q + 1) w
  · unfold composedCertificate
    simp only [zero_add]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro i hi
    rw [hZero a ha i]
    simp

/-- Root release theorem: the source-lift transfer is derived from the explicit
row/edge recoloring formulas; only the old chart certificates remain premises. -/
theorem solution {V : Type} [Fintype V] {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (Q : Nat → Slot G q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q a i * oldClause q x y a i) = 1) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
        Q (newClauseLift q w x y) = 1 ∧
       composedCertificate (q := q + 1) 0 Q (zeroClauseLift (q := q) w x y) = 0) :=
  unconditional_slot_step w x y Q oldCertificate

#print axioms solution
end P06MycielskiUnconditionalStep
end
namespace P06MycielskiUnconditionalStep

private def chartColorMap {q : Nat} (a : Fin (q + 1)) :
    Fin q ⊕ Unit → Fin (q + 1)
  | Sum.inl c => skipColorFin a c
  | Sum.inr _ => a

private theorem skipColorFin_injective {q : Nat} (a : Fin (q + 1)) :
    Function.Injective (skipColorFin a) := by
  intro c d h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [skipColorFin, skipColor] at hv
  split at hv <;> split at hv <;> omega

private theorem skipColorFin_ne {q : Nat} (a : Fin (q + 1)) (c : Fin q) :
    skipColorFin a c ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp [skipColorFin, skipColor] at hv
  split at hv <;> omega

private theorem chartColorMap_bijective {q : Nat} (a : Fin (q + 1)) :
    Function.Bijective (chartColorMap a) := by
  constructor
  · intro s t h
    cases s with
    | inl c =>
      cases t with
      | inl d =>
        have h' : skipColorFin a c = skipColorFin a d := h
        exact congrArg Sum.inl (skipColorFin_injective a h')
      | inr _ =>
        exact False.elim (skipColorFin_ne a c h)
    | inr _ =>
      cases t with
      | inl d =>
        exact False.elim (skipColorFin_ne a d (Eq.symm h))
      | inr _ => rfl
  · intro b
    by_cases hb : b = a
    · exact ⟨Sum.inr (), by simp [chartColorMap, hb]⟩
    · have hneq : b.val ≠ a.val := by
        intro h
        exact hb (Fin.ext h)
      have hlt : b.val < a.val ∨ a.val < b.val := by omega
      rcases hlt with hlt | hgt
      · let c : Fin q := ⟨b.val, by have := a.isLt; omega⟩
        refine ⟨Sum.inl c, ?_⟩
        apply Fin.ext
        have hc : (↑c : Nat) < a.val := by change b.val < a.val; exact hlt
        simp [chartColorMap, skipColorFin, skipColor, hc, c]
      · let c : Fin q := ⟨b.val - 1, by have := b.isLt; omega⟩
        refine ⟨Sum.inl c, ?_⟩
        apply Fin.ext
        have hc : ¬ (↑c : Nat) < a.val := by
          change ¬ (b.val - 1 < a.val)
          omega
        simp [chartColorMap, skipColorFin, skipColor, hc, c]
        omega

private noncomputable def chartColorEquiv {q : Nat} (a : Fin (q + 1)) :
    Fin q ⊕ Unit ≃ Fin (q + 1) :=
  Equiv.ofBijective (chartColorMap a) (chartColorMap_bijective a)

private theorem targetBaseCoverage_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Fin (q + 1)) (v : V) :
    targetSlotClause (G := G) (q := q) w x y
      (targetBaseCoverage (G := G) (q := q) v) =
      (1 + x v a.val) * rowBase (rowPairs q x y a.val v) := by
  let g : Fin (q + 1) → P := fun c => 1 + x v c.val
  have hbase : rowBase (rowPairs q x y a.val v) =
      ∏ c : Fin q, (1 + x v (skipColor a.val c)) := by
    simp [rowBase, rowPairs, Fin.prod_ofFn]
  change (∏ c : Fin (q + 1), g c) =
    (1 + x v a.val) * rowBase (rowPairs q x y a.val v)
  calc
    (∏ c : Fin (q + 1), g c) =
        ∏ z : Fin q ⊕ Unit, g (chartColorMap a z) :=
      (Equiv.prod_comp (chartColorEquiv a) g).symm
    _ = (∏ c : Fin q, g (skipColorFin a c)) * g a := by
      rw [Fintype.prod_sum_type]
      simp [chartColorMap]
    _ = (1 + x v a.val) * rowBase (rowPairs q x y a.val v) := by
      rw [hbase]
      simp [g, skipColorFin, skipColor]
      ring

private theorem targetShadowCoverage_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Fin (q + 1)) (v : V) :
    targetSlotClause (G := G) (q := q) w x y
      (targetShadowCoverage (G := G) (q := q) v) =
      (1 + y v a.val) * rowJ ((rowPairs q x y a.val v).map Prod.snd) := by
  let g : Fin (q + 1) → P := fun c => 1 + y v c.val
  have hshadow : rowJ ((rowPairs q x y a.val v).map Prod.snd) =
      ∏ c : Fin q, (1 + y v (skipColor a.val c)) := by
    simp [rowJ, rowPairs, Fin.prod_ofFn]
  change (∏ c : Fin (q + 1), g c) =
    (1 + y v a.val) * rowJ ((rowPairs q x y a.val v).map Prod.snd)
  calc
    (∏ c : Fin (q + 1), g c) =
        ∏ z : Fin q ⊕ Unit, g (chartColorMap a z) :=
      (Equiv.prod_comp (chartColorEquiv a) g).symm
    _ = (∏ c : Fin q, g (skipColorFin a c)) * g a := by
      rw [Fintype.prod_sum_type]
      simp [chartColorMap]
    _ = (1 + y v a.val) * rowJ ((rowPairs q x y a.val v).map Prod.snd) := by
      rw [hshadow]
      simp [g, skipColorFin, skipColor]
      ring

private theorem targetApexShadowEdge_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Fin (q + 1)) (v : V) :
    targetSlotClause (G := G) (q := q) w x y
      (targetApexShadowEdge (G := G) (q := q) v a) =
      w a.val * y v a.val := by
  simp [targetSlotClause, slotClause, edgeClause, targetApexShadowEdge,
    apexShadowDart, targetColor]

private theorem targetBaseEdge_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (e : Dart G) (c : Fin (q + 1)) :
    targetSlotClause (G := G) (q := q) w x y
      (targetBaseEdge (G := G) (q := q) e c) =
      x e.1.1 c.val * x e.1.2 c.val := by
  simp [targetSlotClause, slotClause, edgeClause, targetBaseEdge, baseDart,
    targetColor]

private theorem targetShadowBaseEdge_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (e : Dart G) (c : Fin (q + 1)) :
    targetSlotClause (G := G) (q := q) w x y
      (targetShadowBaseEdge (G := G) (q := q) e c) =
      y e.1.1 c.val * x e.1.2 c.val := by
  simp [targetSlotClause, slotClause, edgeClause, targetShadowBaseEdge,
    shadowBaseDart, targetColor]

private theorem targetBaseShadowEdge_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (e : Dart G) (c : Fin (q + 1)) :
    targetSlotClause (G := G) (q := q) w x y
      (targetBaseShadowEdge (G := G) (q := q) e c) =
      x e.1.1 c.val * y e.1.2 c.val := by
  simp [targetSlotClause, slotClause, edgeClause, targetBaseShadowEdge,
    baseShadowDart, targetColor]

private theorem targetApexCoverage_eq {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) :
    targetSlotClause (G := G) (q := q) w x y (targetApexCoverage (G := G) (q := q)) =
      apexCoverage (q + 1) w := by
  simp only [targetSlotClause, slotClause, coverageClause, targetApexCoverage,
    targetColor]
  exact (Finset.prod_range (fun c : Nat => 1 + w c)).symm

@[simp] private theorem targetSourceTerm_sum {ι : Type} [Fintype ι]
    [DecidableEq ι] (j₀ : ι) (c : P) (f : ι → P) :
    (∑ j : ι, targetSourceTerm j₀ c j * f j) = c * f j₀ := by
  classical
  simp [targetSourceTerm]

private theorem targetLinearLift_native {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P)
    (x y : V → Nat → P) (a : Fin (q + 1)) (i : Slot G q) :
    targetLinearLift w x y a i = newClauseLift q w x y a.val i := by
  classical
  cases i with
  | inl v =>
      change targetLinearLift w x y a (Sum.inl v) =
        vertexLift q w x y a.val v
      simp only [targetLinearLift, targetCoefficient, add_mul,
        Finset.sum_add_distrib, targetSourceTerm_sum]
      rw [targetBaseCoverage_eq (w := w) (x := x) (y := y) a v,
        targetShadowCoverage_eq (w := w) (x := x) (y := y) a v,
        targetApexShadowEdge_eq (w := w) (x := x) (y := y) a v]
      unfold vertexLift rowCoverageSourceLift rowCoverageLift
      simp [apexGuard, guardPrefix]
      ring
  | inr ec =>
      rcases ec with ⟨e, c⟩
      change targetLinearLift w x y a (Sum.inr (e, c)) =
        graphEdgeLift w x y a.val e c
      simp only [targetLinearLift, targetCoefficient, add_mul,
        Finset.sum_add_distrib, targetSourceTerm_sum]
      rw [targetBaseEdge_eq (w := w) (x := x) (y := y) e (skipColorFin a c),
        targetShadowBaseEdge_eq (w := w) (x := x) (y := y) e (skipColorFin a c),
        targetBaseShadowEdge_eq (w := w) (x := x) (y := y) e (skipColorFin a c),
        targetBaseEdge_eq (w := w) (x := x) (y := y) e a]
      simp only [skipColorFin]
      unfold graphEdgeLift edgeLift
      ring

theorem targetChartCertificate {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P) (x y : V → Nat → P)
    (Q : Nat → Slot G q → P) (a : Fin (q + 1))
    (oldCertificate : ∀ k ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q k i * oldClause q x y k i) = 1) :
    (∑ j : Slot (mycielskiGraph G) (q + 1),
      accumulatedTargetCoefficient w x y Q a j * targetSlotClause w x y j) =
      (if a.val = 0 then apexCoverage (q + 1) w else 0) +
        apexGuard w a.val := by
  classical
  have hApex :
      (∑ j : Slot (mycielskiGraph G) (q + 1),
        (if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) *
          targetSlotClause w x y j) =
        (if a.val = 0 then apexCoverage (q + 1) w else 0) := by
    by_cases ha : a.val = 0
    · have ha0 : a = 0 := Fin.ext ha
      subst a
      simpa [targetSourceTerm, targetApexCoverage_eq] using
        (targetSourceTerm_sum
          (j₀ := targetApexCoverage (G := G) (q := q)) (c := (1 : P))
          (f := targetSlotClause w x y))
    · simp [ha]
  have hOld :
      (∑ j : Slot (mycielskiGraph G) (q + 1),
        (∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j) *
          targetSlotClause w x y j) =
        ∑ i : Slot G q, Q a.val i * targetLinearLift w x y a i := by
    calc
      _ = ∑ j : Slot (mycielskiGraph G) (q + 1),
          ∑ i : Slot G q,
            (Q a.val i * targetCoefficient w x y a i j) *
              targetSlotClause w x y j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.sum_mul]
      _ = ∑ i : Slot G q, ∑ j : Slot (mycielskiGraph G) (q + 1),
          (Q a.val i * targetCoefficient w x y a i j) *
            targetSlotClause w x y j := by
            rw [Finset.sum_comm]
      _ = ∑ i : Slot G q, Q a.val i * targetLinearLift w x y a i := by
            apply Finset.sum_congr rfl
            intro i hi
            calc
              (∑ j : Slot (mycielskiGraph G) (q + 1),
                  (Q a.val i * targetCoefficient w x y a i j) *
                    targetSlotClause w x y j) =
                  ∑ j : Slot (mycielskiGraph G) (q + 1),
                    Q a.val i *
                      (targetCoefficient w x y a i j *
                        targetSlotClause w x y j) := by
                          apply Finset.sum_congr rfl
                          intro j hj
                          ring
              _ = Q a.val i *
                  ∑ j : Slot (mycielskiGraph G) (q + 1),
                    targetCoefficient w x y a i j *
                      targetSlotClause w x y j := by
                          rw [Finset.mul_sum]
              _ = Q a.val i * targetLinearLift w x y a i := by
                    rfl
  have hrow :
      (∑ i : Slot G q, Q a.val i * targetLinearLift w x y a i) =
        apexGuard w a.val := by
    calc
      (∑ i : Slot G q, Q a.val i * targetLinearLift w x y a i) =
          ∑ i : Slot G q, Q a.val i * newClauseLift q w x y a.val i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [targetLinearLift_native]
      _ = apexGuard w a.val *
          (∑ i : Slot G q, Q a.val i * oldClause q x y a.val i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [clauseLift_native]
            ring
      _ = apexGuard w a.val := by
            rw [oldCertificate a.val (Finset.mem_range.mpr a.isLt)]
            simp
  unfold accumulatedTargetCoefficient
  calc
    (∑ j : Slot (mycielskiGraph G) (q + 1),
      ((if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) +
        ∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j) *
        targetSlotClause w x y j) =
      (∑ j : Slot (mycielskiGraph G) (q + 1),
        (if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) *
          targetSlotClause w x y j) +
      (∑ j : Slot (mycielskiGraph G) (q + 1),
        (∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j) *
          targetSlotClause w x y j) := by
        calc
          (∑ j : Slot (mycielskiGraph G) (q + 1),
            ((if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) +
              ∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j) *
              targetSlotClause w x y j) =
            ∑ j : Slot (mycielskiGraph G) (q + 1),
              ((if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) *
                  targetSlotClause w x y j +
                (∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j) *
                  targetSlotClause w x y j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
          _ = (∑ j : Slot (mycielskiGraph G) (q + 1),
                (if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) *
                  targetSlotClause w x y j) +
              (∑ j : Slot (mycielskiGraph G) (q + 1),
                (∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j) *
                  targetSlotClause w x y j) := Finset.sum_add_distrib
    _ = (if a.val = 0 then apexCoverage (q + 1) w else 0) +
        apexGuard w a.val := by rw [hApex, hOld, hrow]
theorem targetCertificate_native {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P) (x y : V → Nat → P)
    (Q : Nat → Slot G q → P)
    (oldCertificate : ∀ k ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q k i * oldClause q x y k i) = 1) :
    targetCertificate w x y Q = 1 := by
  classical
  unfold targetCertificate
  have hchart :
      (∑ a : Fin (q + 1),
        ∑ j : Slot (mycielskiGraph G) (q + 1),
          accumulatedTargetCoefficient w x y Q a j *
            targetSlotClause w x y j) =
      ∑ a : Fin (q + 1),
        ((if a.val = 0 then apexCoverage (q + 1) w else 0) +
          apexGuard w a.val) := by
    apply Finset.sum_congr rfl
    intro a ha
    exact targetChartCertificate w x y Q a oldCertificate
  have hApex :
      (∑ a : Fin (q + 1),
        if a.val = 0 then apexCoverage (q + 1) w else 0) =
        apexCoverage (q + 1) w := by
    simp
  have hGuard :
      (∑ a : Fin (q + 1), apexGuard w a.val) = guardSum (q + 1) w := by
    rw [← Finset.sum_range]
    rfl
  calc
    (∑ a : Fin (q + 1),
      ∑ j : Slot (mycielskiGraph G) (q + 1),
        accumulatedTargetCoefficient w x y Q a j *
          targetSlotClause w x y j) =
        ∑ a : Fin (q + 1),
          ((if a.val = 0 then apexCoverage (q + 1) w else 0) +
            apexGuard w a.val) := hchart
    _ = apexCoverage (q + 1) w + guardSum (q + 1) w := by
      rw [Finset.sum_add_distrib, hApex, hGuard]
    _ = 1 := apex_partition (q + 1) w

theorem targetZeroCertificate_eq_zero {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P) (x y : V → Nat → P)
    (Q : Nat → Slot G q → P) :
    targetZeroCertificate w x y Q = 0 := by
  simp [targetZeroCertificate]

theorem k2_old_chart_certificate (x y : Fin 2 → Nat → P) (a : Nat) :
    (∑ i : Slot k2Graph 1,
      k2OldCoefficients x y a i * oldClause 1 x y a i) = 1 := by
  classical
  let R0 := k2Recolor x y a 0
  let R1 := k2Recolor x y a 1
  have hcov0 :
      oldClause (G := k2Graph) 1 x y a (Sum.inl (0 : Fin 2)) = 1 + R0 := by
    simp [R0, k2Recolor, oldClause, rowOld, rowPairs]
  have hcov1 :
      oldClause (G := k2Graph) 1 x y a (Sum.inl (1 : Fin 2)) = 1 + R1 := by
    simp [R1, k2Recolor, oldClause, rowOld, rowPairs]
  have hedge :
      oldClause (G := k2Graph) 1 x y a
        (Sum.inr (k2ForwardDart, (0 : Fin 1))) = R0 * R1 := by
    simp [R0, R1, k2Recolor, oldClause, k2ForwardDart]
  have hsum :
      (∑ i : Slot k2Graph 1,
        k2OldCoefficients x y a i * oldClause 1 x y a i) =
        oldClause (G := k2Graph) 1 x y a (Sum.inl (0 : Fin 2)) +
          R0 * oldClause (G := k2Graph) 1 x y a (Sum.inl (1 : Fin 2)) +
          oldClause (G := k2Graph) 1 x y a
            (Sum.inr (k2ForwardDart, (0 : Fin 1))) := by
    simp only [k2OldCoefficients, add_mul, Finset.sum_add_distrib,
      targetSourceTerm_sum]
    ring
  rw [hsum, hcov0, hcov1, hedge]
  letI : CharP P 2 :=
    charP_of_injective_algebraMap
      (R := ZMod 2) (A := P) (MvPolynomial.C_injective Nat (ZMod 2)) 2
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  ring_nf
  rw [htwo]
  simp

theorem k2_old_certificate (x y : Fin 2 → Nat → P) :
    ∀ a ∈ Finset.range 2,
      (∑ i : Slot k2Graph 1,
        k2OldCoefficients x y a i * oldClause 1 x y a i) = 1 := by
  intro a ha
  exact k2_old_chart_certificate x y a

end P06MycielskiUnconditionalStep
/-- Generic actual target-slot step retained under an explicit name. -/
theorem targetSlotStep {V : Type} [Fintype V] {G : SimpleGraph V} {q : Nat}
    (w : Nat → P06MycielskiUnconditionalStep.P)
    (x y : V → Nat → P06MycielskiUnconditionalStep.P)
    (Q : Nat → P06MycielskiUnconditionalStep.Slot G q →
      P06MycielskiUnconditionalStep.P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : P06MycielskiUnconditionalStep.Slot G q,
        Q a i * P06MycielskiUnconditionalStep.oldClause q x y a i) = 1) :
    P06MycielskiUnconditionalStep.targetCertificate w x y Q = 1 ∧
      P06MycielskiUnconditionalStep.targetZeroCertificate w x y Q = 0 :=
  ⟨P06MycielskiUnconditionalStep.targetCertificate_native
      w x y Q oldCertificate,
    P06MycielskiUnconditionalStep.targetZeroCertificate_eq_zero w x y Q⟩

/-- Platform root theorem for the explicit K₂ base and its first Mycielski step. -/
theorem solution (w : Nat → P06MycielskiUnconditionalStep.P)
    (x y : Fin 2 → Nat → P06MycielskiUnconditionalStep.P) :
    (P06MycielskiUnconditionalStep.targetCertificate
        (G := P06MycielskiUnconditionalStep.k2Graph) (q := 1) w x y
        (P06MycielskiUnconditionalStep.k2OldCoefficients x y) = 1 ∧
     P06MycielskiUnconditionalStep.targetZeroCertificate
        (G := P06MycielskiUnconditionalStep.k2Graph) (q := 1) w x y
        (P06MycielskiUnconditionalStep.k2OldCoefficients x y) = 0) ∧
      (P06MycielskiUnconditionalStep.iterateGraph
          P06MycielskiUnconditionalStep.k2Graph 1 =
        P06MycielskiUnconditionalStep.mycielskiGraph
          P06MycielskiUnconditionalStep.k2Graph ∧
       Fintype.card
          (P06MycielskiUnconditionalStep.iterateVertices (Fin 2) 1) = 5) := by
  have htarget := targetSlotStep
    (G := P06MycielskiUnconditionalStep.k2Graph) (q := 1) w x y
    (P06MycielskiUnconditionalStep.k2OldCoefficients x y)
    (P06MycielskiUnconditionalStep.k2_old_certificate x y)
  refine ⟨htarget, ⟨rfl, ?_⟩⟩
  change Fintype.card (Fin 2 ⊕ Fin 2 ⊕ Unit) = 5
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

#print axioms _root_.solution
