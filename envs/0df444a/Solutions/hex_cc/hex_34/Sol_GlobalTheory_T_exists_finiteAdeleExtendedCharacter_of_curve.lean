-- Prove2me | solution 1 for GlobalTheory.T.exists_finiteAdeleExtendedCharacter_of_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:13.557232+00:00
-- url     : https://prove2.me/submissions/428d49ce-b01e-43f4-9173-ab4bce3dbbac

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteAdeleExtendedCharacterOfCurve
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_65.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteAdeleExtendedCharacterOfCurveStatement
import Theorems.hex_0b.hex_5b.Thm_GlobalTheory_FinWeil_AdelicChar_exists_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∃ ψ : AE D → ℂ, IsPsi D cc δ ψ := by
  first | exact @GlobalTheory.FinWeil.AdelicChar.exists_psi | exact GlobalTheory.FinWeil.AdelicChar.exists_psi | (intros; apply GlobalTheory.FinWeil.AdelicChar.exists_psi <;> assumption)
end _root_.GlobalTheory.T
