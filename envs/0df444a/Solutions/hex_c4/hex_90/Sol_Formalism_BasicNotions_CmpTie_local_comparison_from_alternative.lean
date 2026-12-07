-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.local_comparison_from_alternative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:44.767505+00:00
-- url     : https://prove2.me/submissions/54640cd4-4f29-49b7-852e-505eae9779ec

import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Definitions.hex_c5.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LogarithmCompat
import Definitions.hex_da.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFIncl
import Definitions.hex_cb.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocTied6OfCmp
import Definitions.hex_76.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonOfComparison
import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
import Theorems.hex_15.hex_30.Thm_Formalism_BasicNotions_CmpTie_cmp_F
import Theorems.hex_ae.hex_3d.Thm_Formalism_BasicNotions_CmpTie_local_comparison_of_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution : ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (P : Formalism.BasicNotions.LocPrime l) (AI : Formalism.BasicNotions.LocAinf l P),
    Nonempty (Formalism.BasicNotions.LocTied6 l P AI) → Nonempty (Formalism.BasicNotions.LocTied l P AI) :=
  fun l _ P AI => local_comparison_of_comparison (cmp_F l) P AI
end Formalism.BasicNotions.CmpTie
