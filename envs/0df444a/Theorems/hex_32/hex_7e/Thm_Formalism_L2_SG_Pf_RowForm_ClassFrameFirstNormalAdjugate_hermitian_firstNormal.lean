-- Prove2me | Theorems.hex_32.hex_7e.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_hermitian_firstNormal
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.hermitian_firstNormal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:58.889974+00:00
-- url     : https://prove2.me/theorems/327e1e84-d5c7-5fe1-b19d-26e11061b8a5
-- title:
--   Class Frame First Normal Adjugate: hermitian first Normal
-- statement:
--   The Class Frame First Normal Adjugate construction uses the hermitian first Normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/FrameZEqLinZu.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/FrameZEqLinZu.lean#L34-L46

import Mathlib
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.hermitian_firstNormal (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (hdet : (ZE X u u' M).det ≠ 0)
    (a : Fin (D.R.rS + 1)) :
    Formalism.L2.SG.Pf.Level.hE X (famE X u a) (nu1E X u u' M) = if a = Fin.last _ then 1 else 0 := by sorry
