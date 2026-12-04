-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.tate_h2_iff_all_finite_extensions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:30:10.883603+00:00
-- url     : https://prove2.me/submissions/29e9d9b2-0481-47fc-9fd6-ca1a1d0badfa

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_d0.hex_44.Thm_GlobalTheory_TateTopCompare_tate_h2_iff_finite_extensions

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
theorem _root_.solution (D : D7) : Formalism.MainNotions.LocalSituation.adm3 D ↔ TateLocalDualityDegreeTwoAll D :=
  forall_congr' fun l => forall_congr' fun _ => forall_congr' fun K => tate_h2_iff_finite_extensions (D.loc l) K
end GlobalTheory.TateTopCompare
