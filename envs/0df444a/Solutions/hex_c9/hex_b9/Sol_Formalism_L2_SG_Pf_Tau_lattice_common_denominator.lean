-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.lattice_common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:02.87913+00:00
-- url     : https://prove2.me/submissions/f95a7af0-024e-45d6-9497-4b8d08f113df

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_22.hex_8f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfFinitelyGenerated
import Definitions.hex_29.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_LatticeVectorsBoundedBelow
import Theorems.hex_30.hex_d7.Thm_UpperTheory_Reformulated_B_LatticeCoordinatesCommonDenominator_lattice_common_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution (I : AutInst) : ∃ b : 𝓞 I.E, b ≠ 0 ∧
    ∀ y ∈ I.L, ∀ i, ∃ c : 𝓞 I.E, (c : I.E) = (b : I.E) * y i := by
  first | exact UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator .. | (apply UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator <;> assumption) | (intros; apply UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator <;> assumption) | (apply @UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator <;> assumption) | (apply @UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.LatticeCoordinatesCommonDenominator.lattice_common_denominator I
end Formalism.L2.SG.Pf.Tau
