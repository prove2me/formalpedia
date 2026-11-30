-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramDual.ints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:47.307982+00:00
-- url     : https://prove2.me/submissions/7c1dfabc-a0b4-4e24-8baf-0decd7e9f25e

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]
namespace GlobalTheory.CompanionTheory.UnramDual
theorem _root_.solution : (valuation E).Integers (RO E) :=
  ⟨Subtype.val_injective, fun x => x.2, fun r hr => ⟨⟨r, hr⟩, rfl⟩⟩
end GlobalTheory.CompanionTheory.UnramDual
