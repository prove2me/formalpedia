-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.PointsLemma.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:16:34.600144+00:00
-- url     : https://prove2.me/submissions/64843926-f3a7-46ff-9b93-149b73233721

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
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size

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
namespace PointsLemma
theorem _root_.solution {D : D7} {L : SizeData₂ D} {X : Prov D} {CR Ck Ch Ah Cc Ac Ch' Ah' Cc' Ac' : ℝ}
    (hh : PPv D L Ch' Ah' ≤ PPv D L Ch Ah) (hc : PPv D L Cc Ac ≤ PPv D L Cc' Ac')
    (h : PointsLemma L X CR Ck Ch Ah Cc Ac) : PointsLemma L X CR Ck Ch' Ah' Cc' Ac' := by
  intro hCR hO j hj hjm ka hn hL hs T c hT hc0 hTc
  obtain ⟨hOd, hOr⟩ := hO
  obtain ⟨be, hbe0, hbe, H⟩ := h hCR ⟨hOd.trans hh, hOr.trans hh⟩ j hj hjm ka hn hL hs T c hT hc0 hTc
  have hsz : 0 ≤ ka.size := le_trans zero_le_one (Wt.one_le_size ka)
  refine ⟨be, hbe0, hbe.trans (mul_le_mul_of_nonneg_right hc hsz), fun th hspan hth => ?_⟩
  obtain ⟨nn, hnn, hsum⟩ := H th hspan (fun i => (hth i).trans (mul_le_mul_of_nonneg_right hh hsz))
  refine ⟨nn, hnn, hsum.trans ?_⟩
  have hr : (0 : ℝ) ≤ (rhoP X CR T c j ka : ℝ) := Nat.cast_nonneg _
  calc (rhoP X CR T c j ka : ℝ) * PPv D L Cc Ac * ka.size
        = (rhoP X CR T c j ka : ℝ) * (PPv D L Cc Ac * ka.size) := by ring
    _ ≤ (rhoP X CR T c j ka : ℝ) * (PPv D L Cc' Ac' * ka.size) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hsz) hr
    _ = (rhoP X CR T c j ka : ℝ) * PPv D L Cc' Ac' * ka.size := by ring
end PointsLemma
end Formalism.MainNotions.WeightFamilies
