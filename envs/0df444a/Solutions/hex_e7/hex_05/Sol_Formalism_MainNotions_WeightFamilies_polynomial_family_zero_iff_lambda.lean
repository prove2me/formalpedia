-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.polynomial_family_zero_iff_lambda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:44:36.314791+00:00
-- url     : https://prove2.me/submissions/1f74d535-2141-4052-bfb1-02c9c5fff73b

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
import Theorems.hex_a6.hex_96.Thm_Formalism_MainNotions_WeightFamilies_sup_bound_at_zero_exponent
import Theorems.hex_80.hex_27.Thm_Formalism_MainNotions_WeightFamilies_q_bound_at_zero_weight_constant
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution {𝒪 : ObjClass} {CG AG C A Ch Ah Cc Ac : ℝ} {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps} {CH : ℝ} :
    PacketAlongFamilyInClass 𝒪 CG AG C A 0 0 Ch Ah Cc Ac Fm CH ↔ LambdaBoundFamilyOnly 𝒪 CG AG C A Fm CH := by
  constructor
  · intro h
    exact PacketAlongFamilyInClass.lam h
  · intro h XF hX hA
    exact ⟨h XF hX hA, fun x hx i => sup_bound_at_zero_exponent _, ⟨0, fun x hx _ i => q_bound_at_zero_weight_constant _ _ _ _ _ _ _⟩⟩
end Formalism.MainNotions.WeightFamilies
