-- Prove2me | Theorems.hex_37.hex_24.Thm_Formalism_L2_SG_Pf_ProdConvCut2_pp_pos_typ_gen
-- name    : Formalism.L2.SG.Pf.ProdConvCut2.pp_pos_typ_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:28.964851+00:00
-- url     : https://prove2.me/theorems/37249302-dc6f-59fb-982e-d5dc29da12bd
-- title:
--   Prod Conv Cut2: pp pos typ gen
-- statement:
--   The Prod Conv Cut2 construction uses the pp pos typ gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PpPosTypGen.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PpPosTypGen.lean#L18-L66

import Mathlib
import Definitions.hex_03.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalFactorsPosTypicalGeneral
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdFull
import Definitions.hex_55.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ParabolicVolume
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PpPosTypGen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdConvCut2
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcVal
  Formalism.L2.SG.Pf.NcVal.VolOrdW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.ProdConvCut2.pp_pos_typ_gen {D : D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (ψ : AddChar (AF X.B.I.F) ℂ)
    (hψ : IsCharAF X.B.I.F ψ) (hs : IsStdChar ψ) (u u' : D.what₂.Word) (v : PlX X) (hv : TypAt X v)
    (l : Fin (D.R.rS + 1)) : 0 < PPX X u u' ψ l v := by sorry
