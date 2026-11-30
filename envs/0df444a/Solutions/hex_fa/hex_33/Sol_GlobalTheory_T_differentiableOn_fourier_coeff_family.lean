-- Prove2me | solution 1 for GlobalTheory.T.differentiableOn_fourier_coeff_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:24.280462+00:00
-- url     : https://prove2.me/submissions/9b626e96-3ad8-4f51-bf84-76765494a146

import Mathlib
import Definitions.hex_ee.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamily
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_15.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamilyStatement
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_differentiableOn_cf_fibre_of_holomorphic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} (a : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ a (cov U g) → ∀ n : Fin g → ℤ, DifferentiableOn ℂ (fun b => cf (fun z => a (b, z)) n) U := by
  first | exact @GlobalTheory.differentiableOn_cf_fibre_of_holomorphic | exact GlobalTheory.differentiableOn_cf_fibre_of_holomorphic | (intros; apply GlobalTheory.differentiableOn_cf_fibre_of_holomorphic <;> assumption)
end _root_.GlobalTheory.T
