-- Prove2me | solution 1 for GlobalTheory.T.thetaMatrixCoeff_eq_zero_unless_character_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:35.808213+00:00
-- url     : https://prove2.me/submissions/f0312c38-b363-4f67-b744-af7bd249ec5f

import Mathlib
import Definitions.hex_2d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffEqZeroUnlessCharacterTrivial
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_dc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffEqZeroUnlessCharacterTrivialStatement
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_CoeffVanish_matrixCoeff_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (ν : Measure (WO V W)) (𝓕 : Set (WO V W)), ν.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 ν → ∀ G G' : WO V W → ℂ, IsThetaFunO ψ V W G → IsThetaFunO ψ V W G' → ∃ U : AddSubgroup (WO V W), IsOpen (U : Set (WO V W)) ∧ ∀ ξ : WO V W, ∀ u ∈ U, u.map (infPart D) = 0 → ψ (symplO V W ξ u) ≠ 1 → ∫ x in 𝓕, heisO ψ V W ξ G x * star (G' x) ∂ν = 0 := by
  first | exact @GlobalTheory.CoeffVanish.matrixCoeff_eq_zero | exact GlobalTheory.CoeffVanish.matrixCoeff_eq_zero | (intros; apply GlobalTheory.CoeffVanish.matrixCoeff_eq_zero <;> assumption)
end _root_.GlobalTheory.T
