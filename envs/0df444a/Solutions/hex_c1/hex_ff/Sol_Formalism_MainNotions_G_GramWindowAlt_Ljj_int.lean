-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.Ljj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:32:13.014171+00:00
-- url     : https://prove2.me/submissions/93e6e7ea-3b81-49db-ac8a-07b56fc19950

import Definitions.hex_a0.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
import Definitions.hex_5f.hex_21.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_SmulMemOfNorm
import Definitions.hex_0f.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LettersAtUPos
import Theorems.hex_ca.hex_17.Thm_Formalism_MainNotions_G_GramWindowAlt_Ljj_le
import Theorems.hex_fd.hex_ed.Thm_Formalism_InvariantFactorPaths_KP_LL_intPol_iff_bnd
import Theorems.hex_9f.hex_7f.Thm_P2M_Formalism_GM_M_intPol_mul__5d0d8163dde2
import Theorems.hex_2e.hex_22.Thm_P2M_Formalism_GM_M_intPol_rename__d2058bf01e91


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality Formalism.MainNotions.G.SymmetricFormBlocks
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (j : Fin G.T.t → ℕ) (jp : ℕ) (v : MvPolynomial (M.BVar N r G.T.t) ℚ_[p])
    (hv : v ∈ Ljj p (r := r) G j jp) : Bnd 1 v := by
  have h := Ljj_le p G (M.IntPol p (M.BVar N r G.T.t)) j jp
    (fun y hy g hg => M.intPol_mul' (M.intPol_rename' _ hy.2.2) hg.2) hv
  exact (Formalism.InvariantFactorPaths.KP.LL.intPol_iff_bnd v).1 h
end Formalism.MainNotions.G.GramWindowAlt
