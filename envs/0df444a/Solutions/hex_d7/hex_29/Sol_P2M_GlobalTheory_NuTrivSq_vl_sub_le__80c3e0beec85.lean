-- Prove2me | solution 1 for P2M_GlobalTheory_NuTrivSq_vl_sub_le__80c3e0beec85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:01:42.562909+00:00
-- url     : https://prove2.me/submissions/fd117f4b-4962-4de8-940f-21f56b3385e6

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VlLeOfMemHatId
import Theorems.hex_9b.hex_f1.Thm_P2M_GlobalTheory_NuTrivSq_vl_le_of_mem_hatId__041826cb9299
import Theorems.hex_67.hex_91.Thm_P2M_GlobalTheory_NuTrivSq_sgA_mem_hatId__9548556566e2
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_NuTrivSq_conj_conj_smul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_38.hex_05.Thm_GlobalTheory_FinWeil_GamAlg_sgA_sgA
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm
import Theorems.hex_89.hex_d0.Thm_GlobalTheory_NormSum_UnramHecke_sgA_sgA
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
open GlobalTheory GlobalTheory.NuTrivSq
variable {D : D7}
open GlobalTheory.Mem.Col2.SplitChar
namespace GlobalTheory.NuTrivSq
theorem _root_.solution {T : Type} {L : LevCh D T} (P : Places L) {y : AE D}
    (h1 : y ∈ hatId D (condE P)) (h2 : y ∈ hatId D (D.host.conj • condE P))
    {PP : HeightOneSpectrum (𝓞 D.host.E)} (hv : PP.under (𝓞 D.host.F) ∈ P.S0) :
    vl D PP y ≤ WithZero.exp (-(condExp P (PP.under (𝓞 D.host.F)) : ℤ)) := by
  obtain ⟨c, hc, hcm, -⟩ := GlobalTheory.Mem.HostCM.host_cm D.R D.host
  set v := PP.under (𝓞 D.host.F) with hvdef
  have hw : (P.w v).under (𝓞 D.host.F) = v := P.under_w hv
  have hle : condE P ≤ (P.w v).asIdeal ^ condExp P v := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv)
  rcases (GlobalTheory.Mem.Chr.under_eq_iff_conjPl c hcm.rank hcm.ne (P.w v) PP).1 (by rw [hw]) with e | h
  · rw [e]
    exact vl_le_of_mem_hatId' (e ▸ hle) h1
  · have e : c.toRingEquiv = D.host.conj.toRingEquiv := RingEquiv.ext hc
    rw [e] at h
    rw [← GlobalTheory.NormSum.UnramHecke.sgA_sgA D y, vl_sgA h]
    have h3 := sgA_mem_hatId' h2
    rw [conj_conj_smul] at h3
    exact vl_le_of_mem_hatId' hle h3
end GlobalTheory.NuTrivSq
