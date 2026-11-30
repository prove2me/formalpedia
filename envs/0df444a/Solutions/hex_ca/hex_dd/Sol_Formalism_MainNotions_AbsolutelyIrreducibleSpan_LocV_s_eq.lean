-- Prove2me | solution 1 for Formalism.MainNotions.AbsolutelyIrreducibleSpan.LocV.s_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:01:24.059231+00:00
-- url     : https://prove2.me/submissions/bc534d66-2d22-4b10-be5e-94a40a06e8dc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.AbsolutelyIrreducibleSpan
open Formalism.BasicNotions
attribute [instance] Lev.nEE Lev.iEE Lev.fEE
open Formalism.BasicNotions.TH (Ix Mat ProvA)
attribute [instance] ThetaTh.aAF ThetaTh.mAF
attribute [instance] LocV.finDat LocV.aPD LocV.mPD LocV.aMS LocV.mMS
namespace Formalism.MainNotions.AbsolutelyIrreducibleSpan
namespace LocV
theorem _root_.solution {D : D7} {V : Lev D} {A : AmbForm D V.S} (X : LocV D V A) : X.s = D.R.r + 6 := by
  have h1 := X.s_odd
  have h2 := X.s_lo
  have h3 := X.s_hi
  have hk := D.R.k_even
  have hm := D.R.m_even
  have hm2 := D.R.two_le_m
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := hk
  obtain ⟨c, hc⟩ := hm
  omega
end LocV
end Formalism.MainNotions.AbsolutelyIrreducibleSpan
