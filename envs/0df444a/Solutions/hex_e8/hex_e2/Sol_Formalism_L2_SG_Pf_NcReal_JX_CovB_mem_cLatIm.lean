-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.mem_cLatIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:13.315509+00:00
-- url     : https://prove2.me/submissions/6bf34259-858b-42d3-9788-bd914e12e78c

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_9c.hex_36.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_aa_sq
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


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
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (u : D.what₂.Word) (a : Fin D.R.rS) (y : InfinitePlace X.B.I.F → ℝ) :
    y ∈ cLat X u (Sum.inr (Sum.inr a)) ↔ ∃ t ∈ Ssub a, imVHom X t = y := by
  have key : cLat X u (Sum.inr (Sum.inr a)) = (Ssub a).map (imVHom X) := by
    have hset : {t | t ∈ ((aaD D a * aaD D a : FIE) : Set D.host.E) ∧ D.host.conj t = -t} =
        ((Ssub a : AddSubgroup D.host.E) : Set D.host.E) := by
      ext t
      rw [Set.mem_setOf_eq, aa_sq]
      exact Iff.rfl
    show AddSubgroup.closure ((fun t v => (embS D (X.pl v) t).im) ''
      {t | t ∈ ((aaD D a * aaD D a : FIE) : Set D.host.E) ∧ D.host.conj t = -t}) = _
    rw [hset]
    show AddSubgroup.closure (⇑(imVHom X) '' ((Ssub a : AddSubgroup D.host.E) : Set D.host.E)) = _
    rw [← AddMonoidHom.map_closure, AddSubgroup.closure_eq]
  rw [key]
  exact AddSubgroup.mem_map
end Formalism.L2.SG.Pf.NcReal.JX.CovB
