-- Prove2me | Theorems.hex_3f.hex_33.Thm_Formalism_L2_SG_Pf_NcReal_JX_law_blkOf
-- name    : Formalism.L2.SG.Pf.NcReal.JX.law_blkOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:52.086513+00:00
-- url     : https://prove2.me/theorems/3f337b24-f745-5157-a585-5f08d4cd098a
-- title:
--   JX: law blk Of
-- statement:
--   The JX construction uses the law blk Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L132-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L132-L166

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.law_blkOf {T : ℝ} (hT : 0 < T) (M M' : ι → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hM : ∀ v, M v ∈ Nset k r) (hM' : ∀ v, M' v ∈ Nset k r) :
    blkOf T (fun v => M v * M' v) = Formalism.L2.SG.NGCut.SplitEmbedding.mlaw (Bk T) (blkOf T M) (blkOf T M') := by sorry
