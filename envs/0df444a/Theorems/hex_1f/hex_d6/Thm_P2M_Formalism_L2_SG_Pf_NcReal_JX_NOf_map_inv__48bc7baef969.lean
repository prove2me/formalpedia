-- Prove2me | Theorems.hex_1f.hex_d6.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_map_inv__48bc7baef969
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_map_inv__48bc7baef969
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:01:33.411894+00:00
-- url     : https://prove2.me/theorems/1fd61db9-506b-52a7-a316-c82dac351092
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX NOf map inv  48bc7baef969: P2 M Formalism L2 SG Pf Nc Real JX NOf map inv  48bc7baef969
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX NOf map inv  48bc7baef969 construction uses the P2 M Formalism L2 SG Pf Nc Real JX NOf map inv  48bc7baef969 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MapInv.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MapInv.lean#L52-L54

import Mathlib
import Definitions.hex_ba.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OneMemZpowZero
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Definitions.hex_0a.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MapInv
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0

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
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable (X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E) (hup : ∀ b a : Fin D.R.rS, a < b → X0 b a = 0)
  (hd : ∀ a, X0 a a = 1)
include hup hd

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_map_inv__48bc7baef969 {K : Type*} [Field K] (f : D.host.E →+* K) : (X0.map f)⁻¹ = X0⁻¹.map f := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«NOf».«map_inv'» := P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_map_inv__48bc7baef969
