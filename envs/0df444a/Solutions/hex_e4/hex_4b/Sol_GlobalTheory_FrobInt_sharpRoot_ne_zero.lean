-- Prove2me | solution 1 for GlobalTheory.FrobInt.sharpRoot_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:51:14.556638+00:00
-- url     : https://prove2.me/submissions/de179673-6a21-4edc-b4e3-88be8e1bc025

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_90.hex_24.Thm_GlobalTheory_FrobInt_sharpRoot_pow_succ
import Theorems.hex_03.hex_2a.Thm_GlobalTheory_FrobInt_mk_sharpRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
open Ideal
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.FrobInt
theorem _root_.solution (a : PreTilt O p) [IsDomain O] (ha : a ≠ 0) (n : ℕ) :
    sharpRoot a n ≠ 0 := by
  intro h0
  apply ha
  have hall : ∀ k, sharpRoot a (n + k) = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have := sharpRoot_pow_succ a (n + k)
      rw [ih] at this
      exact pow_eq_zero_iff hp.out.ne_zero |>.1 this
  have hlow : ∀ k m, sharpRoot a (m + k) = 0 → sharpRoot a m = 0 := by
    intro k
    induction k with
    | zero => intro m h; exact h
    | succ k ih =>
      intro m h
      apply ih
      rw [← sharpRoot_pow_succ, add_assoc, h, zero_pow hp.out.ne_zero]
  refine Perfection.ext fun m => ?_
  show PreTilt.coeff m a = PreTilt.coeff m 0
  rw [map_zero, ← mk_sharpRoot, hlow n m (by rw [add_comm]; exact hall m), map_zero]
end GlobalTheory.FrobInt
