-- Prove2me | solution 1 for Formalism.MainNotions.AbsolutelyIrreducibleSpan.stmtFam_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:56:01.223157+00:00
-- url     : https://prove2.me/submissions/5a67eb65-cc72-4164-b964-9139f50645a7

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
import Theorems.hex_9f.hex_c6.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_hypGap_fam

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
theorem _root_.solution (𝒪 : ObjClass) (𝒞 : Formalism.MainNotions.FamClass) (h : RealisationStatementAll 𝒪) : FamilyErrorExponentBound 𝒪 𝒞 := by
  intro K
  obtain ⟨C, Ch, Ch', hK⟩ := h K
  refine ⟨C, Ch, Ch', ?_⟩
  intro eps Fm CH _ VF AF XF hIn hAdm
  obtain ⟨x0, hx0⟩ := hAdm
  have key : ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      aux₃ (Fm.D x i) (Fm.L x i) (XF x hx i) C Ch Ch' := by
    intro x hx hle i
    obtain ⟨hS, hA⟩ := hx0 x hx hle i
    exact hK (Fm.D x i) (Fm.L x i) (Fm.X x i) (VF x hx i) (AF x hx i) (XF x hx i) (hIn x hx i)
      ⟨hypGap_fam Fm x hx i (XF x hx i), hS⟩ hA
  exact ⟨⟨x0, fun x hx hle i => (key x hx hle i).1⟩, ⟨x0, fun x hx hle i => (key x hx hle i).2.1⟩,
    ⟨x0, fun x hx hle i => (key x hx hle i).2.2⟩⟩
end Formalism.MainNotions.AbsolutelyIrreducibleSpan
