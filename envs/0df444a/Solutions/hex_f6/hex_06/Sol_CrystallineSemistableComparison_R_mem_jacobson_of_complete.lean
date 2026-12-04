-- Prove2me | solution 1 for CrystallineSemistableComparison.R.mem_jacobson_of_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:47.860888+00:00
-- url     : https://prove2.me/submissions/de00a1b8-5317-4729-9fc6-3c41c765ea23

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
namespace CrystallineSemistableComparison.R
theorem _root_.solution (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S] : ϖ ∈ (⊥ : Ideal S).jacobson :=
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self ϖ)
end CrystallineSemistableComparison.R
