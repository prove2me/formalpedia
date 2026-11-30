-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.coeff_splitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:23:12.209856+00:00
-- url     : https://prove2.me/submissions/51975319-e724-44d3-be21-6273a17620ad

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_29.hex_9c.Thm_GlobalTheory_FlagCurveCore_splitAt_self
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_FlagCurveCore_splitAt_ne
import Theorems.hex_cc.hex_7b.Thm_GlobalTheory_FlagCurveCore_splitAt_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution (z : σ) (Q : MvPolynomial σ ℝ) (e : σ →₀ ℕ) (he : e z = 0) (k : ℕ) :
    coeff (e + Finsupp.single z k) Q = coeff e ((splitAt z Q).coeff k) := by
  induction Q using MvPolynomial.induction_on generalizing e k with
  | C a =>
    rw [splitAt_C, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, coeff_C, if_neg, coeff_zero]
      intro h
      have := DFunLike.congr_fun h z
      simp [he] at this
      exact hk this.symm
  | add p q hp hq => simp [hp e he k, hq e he k]
  | mul_X p y hp =>
    rw [map_mul]
    by_cases hy : y = z
    · subst hy
      rw [splitAt_self]
      cases k with
      | zero => simp [coeff_mul_X', he]
      | succ k =>
        rw [Polynomial.coeff_mul_X, Finsupp.single_add, ← add_assoc, coeff_mul_X, hp e he]
    · rw [splitAt_ne hy, Polynomial.coeff_mul_C, coeff_mul_X', coeff_mul_X']
      have h1 : (y ∈ (e + Finsupp.single z k).support) ↔ y ∈ e.support := by
        simp [Finsupp.single_apply, Ne.symm hy]
      by_cases h2 : y ∈ e.support
      · rw [if_pos h2, if_pos (h1.2 h2), ← hp _ (by simp [he])]
        congr 1
        ext w
        by_cases hw : w = z
        · subst hw; simp [he, Finsupp.single_apply, hy]
        · simp [Finsupp.single_apply, Ne.symm hw]
      · rw [if_neg h2, if_neg (fun h => h2 (h1.1 h))]
end GlobalTheory.FlagCurveCore
