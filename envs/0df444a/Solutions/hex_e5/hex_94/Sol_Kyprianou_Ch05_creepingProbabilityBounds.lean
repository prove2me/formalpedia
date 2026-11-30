-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:15:59.030959+00:00
-- url     : https://prove2.me/submissions/e822f185-1805-45d8-9fd7-4931de3b88c2

import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_ae.hex_94.Thm_Kyprianou_Ch05_creepingMarkovSandwichV1
import Theorems.hex_c7.hex_bf.Thm_Kyprianou_Ch05_creepingLeftUpperSemicontinuousV1
import Theorems.hex_31.hex_2d.Thm_Kyprianou_Ch05_creepingNearZeroSupV1
import Theorems.hex_bb.hex_e3.Thm_Kyprianou_Ch05_creepingNearHighPointsFromSupV1
import Theorems.hex_c7.hex_bf.Thm_Kyprianou_Ch05_creepingQuadraticGapV1
import Theorems.hex_2c.hex_5d.Thm_Kyprianou_Ch05_creepingRootSeparationV1
import Theorems.hex_eb.hex_08.Thm_Kyprianou_Ch05_creepingHighBranchPropagationV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- Use the stopped-process probability inequalities, backward-window upper semicontinuity and near-zero supremum. The quadratic gap and accepted high-branch lemma exclude the low root. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
 :
  let p := creepingProbability P Y death
  (((∃ x : Real, 0 < x ∧ 0 < p x) →
     Tendsto
       (fun epsilon : Real =>
         sSup (p '' Set.Ioo (0 : Real) epsilon))
       (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ∧
   (∀ x : Real, 0 < x → 3 / 4 < p x →
     ∀ y : Real, 0 < y → y ≤ x →
       1 / 2 + Real.sqrt (p x - 3 / 4) ≤ p y))
 := by
  classical
  let p := creepingProbability P Y death
  have hRange (t : ℝ) : 0 ≤ p t ∧ p t ≤ 1 := creepingProbabilityRangeV1 P Y death t
  have hM := creepingMarkovSandwichV1 P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite
  have hL := creepingLeftUpperSemicontinuousV1 P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite
  have hN := creepingNearZeroSupV1 P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite
  refine ⟨hN, ?_⟩
  intro x hx hc y hy hyx
  let z := Real.sqrt (p x - 3/4)
  have hz : 0 < z := Real.sqrt_pos.2 (by linarith)
  have hz2 : z^2 = p x - 3/4 := Real.sq_sqrt (by linarith)
  have hSelf : 1/2 + z ≤ p x := by
    by_contra! hh
    have ht := mul_pos (sub_pos.mpr (show p x - 1/2 < z by linarith))
      (show 0 < z + (p x - 1/2) by linarith)
    nlinarith [sq_nonneg (p x-1)]
  have hNear := creepingNearHighPointsFromSupV1 p (hN ⟨x,hx,by linarith⟩)
  have hGap : ∀ t ∈ Ioc (0 : ℝ) x, p t ≤ 1/2-z ∨ 1/2+z ≤ p t := by
    intro t ht
    by_cases htx : t = x
    · subst t
      exact Or.inr hSelf
    have hb : 0 < x-t := sub_pos.mpr (lt_of_le_of_ne ht.2 htx)
    have h1 := (hM t (x-t) ht.1 hb).2
    have h2 := (hM (x-t) t hb ht.1).2
    rw [show t+(x-t)=x by ring] at h1
    rw [show x-t+t=x by ring, mul_comm (p (x-t)) (p t)] at h2
    exact creepingRootSeparationV1 (p t) (p x) hc
      (creepingQuadraticGapV1 (p t) (p (x-t)) (p x) (hRange t).1 (hRange t).2 h2 h1)
  exact creepingHighBranchPropagationV1 p x (1/2-z) (1/2+z) hx
    (by linarith) (by linarith) (hSelf.trans (hRange x).2)
    (fun t _ => (hRange t).1) (fun a b ha hb => (hM a b ha hb).1)
    hNear hL hGap y ⟨hy,hyx⟩
