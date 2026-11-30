-- Prove2me | Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
-- name    : Formalism.MainNotions.WeightAlgebra.ClosedSupNormFirstForm.fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:53:27.663299+00:00
-- url     : https://prove2.me/theorems/1030204b-014c-451a-b2f3-4178d3ba4472
-- title:
--   Closed Sup Norm First Form: fixed
-- statement:
--   The Closed Sup Norm First Form construction uses the fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L602-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L602-L612

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.WeightAlgebra.ClosedSupNormFirstForm.fixed {𝒪 : ObjClass} {𝒞 : Formalism.MainNotions.FamClass} (h : ClosedSupNormFirstForm 𝒪 𝒞) (K : KAdm) (H : KHyp)
    (hK : 2 ≤ K.CRm) : ∃ Ch Ah : ℝ, ∀ Cq Aq : ℝ, ∃ C2 A2 CR : ℝ,
    Formalism.MainNotions.Closed 𝒞 (fun Fm CH => PeriodFamilyStatement 𝒪 K H Ch Ah Cq Aq C2 A2 CR Fm CH) := by sorry
