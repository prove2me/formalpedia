-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.sU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:31:39.392269+00:00
-- url     : https://prove2.me/submissions/db2d306c-12e5-49f0-adc8-7f6435c9d333

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_00.hex_c0.Thm_Formalism_L2_SG_FixedDecomposition_smat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n k : ℕ} (ε : Fin n → Bool) (wf : Fin k → Fin n → ℂ)
  (hon : ∀ a b, hJ ε (wf a) (wf b) = if a = b then 1 else 0)
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution (M M' : {G : Matrix (Fin k) (Fin k) ℂ // Gᴴ * G = 1}) (hMM : (M.1 * M'.1)ᴴ * (M.1 * M'.1) = 1) :
    sU ε wf hon M * sU ε wf hon M' = sU ε wf hon ⟨M.1 * M'.1, hMM⟩ := by
  apply Subtype.ext
  apply Units.ext
  show smat (Formalism.REAL.Jm ε) wf M.1 * smat (Formalism.REAL.Jm ε) wf M'.1 = smat (Formalism.REAL.Jm ε) wf (M.1 * M'.1)
  exact smat_mul ε wf hon M.1 M'.1
end Formalism.L2.SG.FixedDecomposition
