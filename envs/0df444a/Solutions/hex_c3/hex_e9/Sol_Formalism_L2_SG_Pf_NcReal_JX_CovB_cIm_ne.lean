-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.cIm_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:19:37.597484+00:00
-- url     : https://prove2.me/submissions/a303f86f-b48f-4951-87b1-137ded63d9a0

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_66.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_embS_add_conj
import Theorems.hex_a6.hex_9f.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_sqrtMinusD_ne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1c.hex_8f.Thm_Formalism_HC_HostRaw_conj_sqd
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
private theorem conj_sqrtMinusD' : D.host.conj D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  first
    | exact D.host.conj_sqd
    | exact Formalism.HC.HostRaw.conj_sqd _
    | exact Formalism.HC.HostRaw.conj_sqd
variable (X : HidaSetting D)
private theorem embS_sqrtMinusD_re_eq_zero (τ : D.what₂.Tau) : (embS D τ D.host.sqrtMinusD).re = 0 := by
  have h := congrArg Complex.re (embS_add_conj τ D.host.sqrtMinusD)
  rw [conj_sqrtMinusD', add_neg_cancel, map_zero, Complex.zero_re, Complex.ofReal_re] at h
  linarith
end Formalism.L2.SG.Pf.NcReal.JX.CovB
end
end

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
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (v : InfinitePlace X.B.I.F) : cIm X v ≠ 0 := by
  intro h
  apply sqrtMinusD_ne (D := D)
  apply (embS D (X.pl v)).injective
  rw [map_zero]
  exact Complex.ext (embS_sqrtMinusD_re_eq_zero (X.pl v)) h
end Formalism.L2.SG.Pf.NcReal.JX.CovB
