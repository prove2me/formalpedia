-- Prove2me | Theorems.hex_1b.hex_29.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_liftCell_of
-- name    : Formalism.L2.SG.Pf.RowForm.RealDecompL.liftCell_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:06:16.228587+00:00
-- url     : https://prove2.me/theorems/1b29f22c-eacf-5c21-b41b-7fc52ce9a010
-- title:
--   Real Decomp L: lift Cell of
-- statement:
--   The Real Decomp L construction uses the lift Cell of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompL.lean#L301-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompL.lean#L301-L310

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.RowForm.RealDecompL.liftCell_of (t : TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (hrel : t.relevant) (hat : ∃ w, t.toTerm.atPt w) :
    ∃ L U : PairVal.MatR D, IsLoUni L ∧ IsUpUni U ∧
      ZhatOM (ZhatL (lf D (X.Fu u)) t.frame) = L * ptMat (PairVal.ptOf t.toTerm) * U ∧
      ∀ v, RealObj.ZhatO (RealObj.ZX X u u' 1 t.pt.1 v) =
        (L * ptMat (PairVal.ptOf t.toTerm) * U).map (fun x => X.B.I.φ v (X.ιE.symm x)) := by sorry
