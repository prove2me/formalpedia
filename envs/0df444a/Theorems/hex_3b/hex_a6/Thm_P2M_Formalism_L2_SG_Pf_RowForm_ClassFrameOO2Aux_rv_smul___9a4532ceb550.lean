-- Prove2me | Theorems.hex_3b.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550
-- name    : P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:42:54.212372+00:00
-- url     : https://prove2.me/theorems/3ba6556d-f6f9-5105-a01a-9b5302e54a30
-- title:
--   P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv smul   9a4532ceb550: P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv smul   9a4532ceb550
-- statement:
--   The P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv smul   9a4532ceb550 construction uses the P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv smul   9a4532ceb550 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L139-L141

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting

theorem P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550 (v : NumberField.InfinitePlace X.B.I.F) (c : X.B.I.E) (x : Fin X.B.I.n → X.B.I.E) :
    rv X.B.I v (c • x) = X.B.I.φ v c • rv X.B.I v x := by sorry

alias «Formalism».«L2».«SG».«Pf».«RowForm».«ClassFrameOO2Aux».«rv_smul''» := P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550
