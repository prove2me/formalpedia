-- Prove2me | solution 1 for UpperTheory.Lit.Cmp.locTied_of6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:26.904685+00:00
-- url     : https://prove2.me/submissions/6ea9a666-570e-40e4-a7ae-55e4f3967729

import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
import Definitions.hex_91.hex_f6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTiedOf6
import Theorems.hex_c4.hex_90.Thm_Formalism_BasicNotions_CmpTie_local_comparison_from_alternative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Lit.Cmp
theorem _root_.solution : ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (P : Formalism.BasicNotions.LocPrime l) (AI : Formalism.BasicNotions.LocAinf l P),
    Nonempty (Formalism.BasicNotions.LocTied6 l P AI) → Nonempty (Formalism.BasicNotions.LocTied l P AI) :=
  Formalism.BasicNotions.CmpTie.local_comparison_from_alternative
end UpperTheory.Lit.Cmp
