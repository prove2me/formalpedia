-- Prove2me | solution 1 for GlobalTheory.FixedByDense.genFix_sit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:11.12913+00:00
-- url     : https://prove2.me/submissions/c951a921-ad54-4f7e-86e7-8836c456ca14

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_0b.hex_00.Thm_GlobalTheory_FixedByDense_genFix_of_dense
import Theorems.hex_87.hex_9b.Thm_GlobalTheory_FixedByDense_t2Space_lattice_V_of_good_situation
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_FixedByDense_dense_PGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.FixedByDense
theorem _root_.solution (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K LL : FinExt l)
    (hl2 : l ≠ 2) (h : Good K 1 LL) : GenFix (sit LT HW l AI K 1 LL h) :=
  genFix_of_dense _ (t2Space_lattice_V_of_good_situation LT HW AI K 1 LL h) (dense_PGen LT HW AI K LL hl2 h)
end GlobalTheory.FixedByDense
