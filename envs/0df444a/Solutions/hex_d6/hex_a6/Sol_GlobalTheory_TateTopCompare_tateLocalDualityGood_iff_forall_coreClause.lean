-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.tateLocalDualityGood_iff_forall_coreClause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:18:43.152463+00:00
-- url     : https://prove2.me/submissions/ecb0f000-5e50-4d19-8102-a919c418ad6f

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_75.hex_9f.Thm_GlobalTheory_TateTopCompare_coreClause_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
namespace GlobalTheory.TateTopCompare
theorem _root_.solution (D : D7) : TateLocalDualityDegreeTwoGood D ↔
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL →
      CoreClause (D.loc l) K LL :=
  forall_congr' fun l => forall_congr' fun _ => forall_congr' fun K => forall_congr' fun _ =>
    forall_congr' fun LL => forall_congr' fun _ => (coreClause_iff (D.loc l) K LL).symm
end GlobalTheory.TateTopCompare
