-- Prove2me | solution 1 for GlobalTheory.Glob.IntegralWittCoefficients.Model.nonempty_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:43.479417+00:00
-- url     : https://prove2.me/submissions/19c95ce0-46cd-4880-9246-cd6f28ac4c31

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_0a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyLiftObj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.Glob.IntegralWittCoefficients.Model
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
namespace GlobalTheory.Glob.IntegralWittCoefficients.Model
theorem _root_.solution (p : ℕ) [Fact p.Prime] : Nonempty (Qbar →+* ℂ_[p]) :=
  haveI : Algebra.IsAlgebraic ℚ Qbar := algebraicClosure.isAlgebraic ℚ ℂ
  ⟨(IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ_[p])).toRingHom⟩
end GlobalTheory.Glob.IntegralWittCoefficients.Model
