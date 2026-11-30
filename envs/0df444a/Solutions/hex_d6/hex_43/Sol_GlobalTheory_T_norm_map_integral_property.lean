-- Prove2me | solution 1 for GlobalTheory.T.norm_map_integral_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:08.513771+00:00
-- url     : https://prove2.me/submissions/6d4201da-dc21-4fae-a537-15977e336275

import Mathlib
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_15.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralPropertyStatement
import Theorems.hex_71.hex_3c.Thm_GlobalTheory_CompanionTheory_UnitNorm_exists_integral_norm_of_unit_norm_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.D0a → PositivityTheory.Rg.Tf.Loc.IntegralBasisUnramified → PositivityTheory.Rg.Tf.Loc.TraceOneIntegralElement → PositivityTheory.Rg.Tf.Loc.N3 → PositivityTheory.Rg.Tf.Loc.N4 := by
  first | exact @GlobalTheory.CompanionTheory.UnitNorm.exists_integral_norm_of_unit_norm_surjective | exact GlobalTheory.CompanionTheory.UnitNorm.exists_integral_norm_of_unit_norm_surjective | (intros; apply GlobalTheory.CompanionTheory.UnitNorm.exists_integral_norm_of_unit_norm_surjective <;> assumption)
end _root_.GlobalTheory.T
