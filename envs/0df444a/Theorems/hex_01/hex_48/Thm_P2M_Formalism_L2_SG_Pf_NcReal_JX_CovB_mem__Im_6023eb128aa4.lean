-- Prove2me | Theorems.hex_01.hex_48.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem__Im_6023eb128aa4
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem__Im_6023eb128aa4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:41:22.880193+00:00
-- url     : https://prove2.me/theorems/0148884b-f7d9-5f10-914e-92b0f819fb2d
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX Cov B mem  Im 6023eb128aa4: P2 M Formalism L2 SG Pf Nc Real JX Cov B mem  Im 6023eb128aa4
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX Cov B mem  Im 6023eb128aa4 construction uses the P2 M Formalism L2 SG Pf Nc Real JX Cov B mem  Im 6023eb128aa4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ReImESymmAdd.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ReImESymmAdd.lean#L222-L226

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
variable (X : HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem__Im_6023eb128aa4 (a : Fin D.R.rS) (g) : g ∈ ΓIm X a ↔ ∃ t ∈ IIm a, reImHom X (embVHom X t) = g := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«CovB».«mem_ΓIm» := P2M_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem__Im_6023eb128aa4
