-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.cst_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:57:50.871703+00:00
-- url     : https://prove2.me/submissions/24f41b32-d11f-416c-86eb-9088b008f14c

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
import Theorems.hex_ff.hex_25.Thm_PositivityTheory_Rg_Cz_J_iM_neg
import Theorems.hex_45.hex_3c.Thm_PositivityTheory_Rg_Cz_J_ip_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
open PositivityTheory.Rg.Cz
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (i j k : InfinitePlace E × Fin a × Fin a) : cst j i k = -cst i j k := by
  rw [cst, cst, ← neg_sub, iM_neg, neg_neg, ← ip_neg, neg_neg]
end PositivityTheory.Rg.Cz.J
