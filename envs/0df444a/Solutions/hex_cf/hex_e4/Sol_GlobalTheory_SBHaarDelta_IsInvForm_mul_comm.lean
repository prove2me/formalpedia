-- Prove2me | solution 1 for GlobalTheory.SBHaarDelta.IsInvForm.mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:45.754284+00:00
-- url     : https://prove2.me/submissions/11b777f7-180c-45b4-850b-597ba2f80d43

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
import Theorems.hex_88.hex_76.Thm_GlobalTheory_SBHaarDelta_indicator_one_mem
import Theorems.hex_55.hex_d0.Thm_GlobalTheory_SBHaarDelta_eventually_periodic
import Theorems.hex_58.hex_22.Thm_GlobalTheory_SBHaarDelta_IsInvForm_sum
import Theorems.hex_9a.hex_d9.Thm_GlobalTheory_SBHaarDelta_exists_compact_open
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_7c.hex_dc.Thm_GlobalTheory_RootEx_exists_finset_eq_sum_indicator_of_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.SBHaarDelta
open scoped Topology
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
namespace GlobalTheory.SBHaarDelta
namespace IsInvForm
theorem _root_.solution [NonarchimedeanAddGroup G] [LocallyCompactSpace G] {L I : (G → ℂ) → ℂ}
    (hL : IsInvForm L) (hI : IsInvForm I) {f g : G → ℂ} (hf : f ∈ SB G) (hg : g ∈ SB G) :
    L f * I g = L g * I f := by
  obtain ⟨V, hV, hVc, hVU⟩ := exists_compact_open ((eventually_periodic hf).and (eventually_periodic hg))
  obtain ⟨s, hs⟩ := GlobalTheory.RootEx.exists_finset_eq_sum_indicator_of_periodic hf.2 V hV.2 fun x y hy => (hVU hy).1 x
  obtain ⟨u, hu⟩ := GlobalTheory.RootEx.exists_finset_eq_sum_indicator_of_periodic hg.2 V hV.2 fun x y hy => (hVU hy).2 x
  have he := indicator_one_mem hV hVc
  have a1 := (hL.sum he f s).2
  have a2 := (hI.sum he f s).2
  have a3 := (hL.sum he g u).2
  have a4 := (hI.sum he g u).2
  rw [← funext hs] at a1 a2
  rw [← funext hu] at a3 a4
  rw [a1, a2, a3, a4]; ring
end IsInvForm
end GlobalTheory.SBHaarDelta
