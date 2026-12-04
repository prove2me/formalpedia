-- Prove2me | solution 2 for GlobalTheory.PSer.Laws.untilt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:40.836242+00:00
-- url     : https://prove2.me/submissions/0d3f778b-bce0-450e-b6b2-204aafe1367d

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Laws
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.PSer.Laws
theorem _root_.solution : (0 : Fl l).untilt = 0 :=
  Perfection.teichmuller_zero
end GlobalTheory.PSer.Laws
