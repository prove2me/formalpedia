-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.arith5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:14:27.74094+00:00
-- url     : https://prove2.me/submissions/5f862ee8-8c14-4f57-854f-ec7992ad9e44

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.flipTwoThree
section PA
open Formalism.BasicNotions NumberField Finset
section Use
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree
end Use
end PA
section PB
open Formalism.BasicNotions NumberField Finset
end PB
section PC
open Formalism.BasicNotions NumberField Finset
end PC
section PD
open Formalism.BasicNotions NumberField Finset
end PD
section PE
open Formalism.BasicNotions NumberField Finset
end PE
section PF
open Formalism.BasicNotions NumberField Finset
end PF
section PG
open Formalism.BasicNotions NumberField Finset
end PG
section PH
open Formalism.BasicNotions NumberField Finset
end PH
section PI
open Formalism.BasicNotions NumberField Finset
end PI
section Z2
open Formalism.BasicNotions
end Z2
section Z56a
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
end Z56a
section Z56
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
private theorem mulmax_lemma (C K P X Y : ℝ) (hP : 0 ≤ P) (hX : 0 ≤ X) (hXY : X ≤ K * Y) :
    C * (P * X) ≤ max C 0 * K * (P * Y) := by
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  calc C * (P * X) ≤ max C 0 * (P * X) := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hP hX)
    _ ≤ max C 0 * (P * (K * Y)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXY hP) h0
    _ = max C 0 * K * (P * Y) := by ring
end Z56
section Ms
open Formalism.BasicNotions NumberField
end Ms
section Z1a
open Formalism.BasicNotions NumberField
end Z1a
section Z1b
open Formalism.BasicNotions NumberField
end Z1b
section continuousCocycles
open Formalism.BasicNotions NumberField
end continuousCocycles
section JI
open Formalism.BasicNotions NumberField
end JI
section JG
open MeasureTheory
end JG
section GrowthPolynomialOperator
open MeasureTheory Complex
end GrowthPolynomialOperator
section HilbertSchmidtNorm
open MeasureTheory Complex
variable {ι : Type} [Fintype ι]
end HilbertSchmidtNorm
section PB3
open MeasureTheory Complex
end PB3
section Z1d
open Formalism.BasicNotions
end Z1d
section UF
open Formalism.BasicNotions NumberField MeasureTheory
end UF
section MV1
open Formalism.BasicNotions NumberField MeasureTheory Complex
end MV1
section MV2
open Formalism.BasicNotions NumberField MeasureTheory Complex
end MV2
section crystallineCocycles
open Formalism.BasicNotions
end crystallineCocycles
section PJ
open Formalism.BasicNotions NumberField
end PJ
end Formalism.MainNotions.flipTwoThree
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (C K n a lk f k b' Sc lT L : ℝ) (hK1 : 1 ≤ K) (hn : 0 ≤ n) (ha : 0 ≤ a) (hlk : 0 ≤ lk)
    (hf : 0 ≤ f) (hk : 0 ≤ k) (hb : 0 ≤ b') (hS : 0 ≤ Sc) (hT : 0 ≤ lT) (hL : 0 ≤ L) :
    C * n * a * lk ≤ max C 0 * K * n * a * lk ∧
    C * f * k * (b' + K * Sc) * lk ≤ max C 0 * K * f * k * (b' + Sc) * lk ∧
    C * f * (K * Sc) * lT ≤ max C 0 * K * f * Sc * lT ∧
    C * f * k ^ 2 * L ≤ max C 0 * K * f * k ^ 2 * L := by
  have hK0 : 0 ≤ K := by linarith
  have hX2 : b' + K * Sc ≤ K * (b' + Sc) := by nlinarith [mul_nonneg (sub_nonneg.2 hK1) hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc C * n * a * lk = C * ((n * a * lk) * 1) := by ring
      _ ≤ max C 0 * K * ((n * a * lk) * 1) :=
        mulmax_lemma C K _ 1 1 (mul_nonneg (mul_nonneg hn ha) hlk) zero_le_one (by linarith)
      _ = max C 0 * K * n * a * lk := by ring
  · calc C * f * k * (b' + K * Sc) * lk = C * ((f * k * lk) * (b' + K * Sc)) := by ring
      _ ≤ max C 0 * K * ((f * k * lk) * (b' + Sc)) :=
        mulmax_lemma C K _ _ _ (mul_nonneg (mul_nonneg hf hk) hlk) (add_nonneg hb (mul_nonneg hK0 hS)) hX2
      _ = max C 0 * K * f * k * (b' + Sc) * lk := by ring
  · calc C * f * (K * Sc) * lT = C * ((f * lT) * (K * Sc)) := by ring
      _ ≤ max C 0 * K * ((f * lT) * Sc) :=
        mulmax_lemma C K _ _ _ (mul_nonneg hf hT) (mul_nonneg hK0 hS) le_rfl
      _ = max C 0 * K * f * Sc * lT := by ring
  · calc C * f * k ^ 2 * L = C * ((f * k ^ 2 * L) * 1) := by ring
      _ ≤ max C 0 * K * ((f * k ^ 2 * L) * 1) :=
        mulmax_lemma C K _ 1 1 (mul_nonneg (mul_nonneg hf (sq_nonneg k)) hL) zero_le_one (by linarith)
      _ = max C 0 * K * f * k ^ 2 * L := by ring
end Formalism.MainNotions.flipTwoThree
