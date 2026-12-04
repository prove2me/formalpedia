-- Prove2me | solution 1 for GlobalTheory.InertConjVal.bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:00:53.796147+00:00
-- url     : https://prove2.me/submissions/d8996d87-9c36-4845-929e-6a06497077a3

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertConjVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertConjVal
theorem _root_.solution (σ : E →ₐ[F] E) : Function.Bijective σ := by
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact σ.bijective
end GlobalTheory.InertConjVal
