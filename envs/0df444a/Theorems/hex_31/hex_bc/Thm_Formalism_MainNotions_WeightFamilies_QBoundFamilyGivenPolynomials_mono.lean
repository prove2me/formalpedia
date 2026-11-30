-- Prove2me | Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
-- name    : Formalism.MainNotions.WeightFamilies.QBoundFamilyGivenPolynomials.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:56:20.550049+00:00
-- url     : https://prove2.me/theorems/31bc0985-cf1f-4573-9ac9-17a691ba377f
-- title:
--   QBound Family Given Polynomials: mono
-- statement:
--   The QBound Family Given Polynomials construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightFamilies.lean#L593-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightFamilies.lean#L593-L598

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF

theorem Formalism.MainNotions.WeightFamilies.QBoundFamilyGivenPolynomials.mono {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps} {XF : ProvF Fm} {CR Ck Ch Ah Cc Ac Ch' Ah' Cc' Ac' : ℝ}
    (h1 : 0 ≤ Ch') (h2 : Ch' ≤ Ch) (h3 : Ah' ≤ Ah) (h4 : 0 ≤ Cc) (h5 : Cc ≤ Cc') (h6 : Ac ≤ Ac')
    (h : QBoundFamilyGivenPolynomials Fm XF CR Ck Ch Ah Cc Ac) : QBoundFamilyGivenPolynomials Fm XF CR Ck Ch' Ah' Cc' Ac' := by sorry
