-- Prove2me | Theorems.hex_00.hex_c0.Thm_Formalism_L2_SG_FixedDecomposition_smat_mul
-- name    : Formalism.L2.SG.FixedDecomposition.smat_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:44:22.41763+00:00
-- url     : https://prove2.me/theorems/00c0da97-41e0-5648-a238-fb060d75f3e4
-- title:
--   Fixed Decomposition: smat mul
-- statement:
--   The Fixed Decomposition construction uses the smat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FixedDecomposition.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FixedDecomposition.lean#L42-L56

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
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
include hon

theorem Formalism.L2.SG.FixedDecomposition.smat_mul (G G' : Matrix (Fin k) (Fin k) ℂ) :
    smat (Formalism.REAL.Jm ε) wf G * smat (Formalism.REAL.Jm ε) wf G' = smat (Formalism.REAL.Jm ε) wf (G * G') := by sorry
