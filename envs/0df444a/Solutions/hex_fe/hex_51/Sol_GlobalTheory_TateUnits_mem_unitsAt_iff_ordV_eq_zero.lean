-- Prove2me | solution 1 for GlobalTheory.TateUnits.mem_unitsAt_iff_ordV_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:42:52.433124+00:00
-- url     : https://prove2.me/submissions/830b3740-ff4a-498a-b630-ffb470da20f3

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIffOrderZero
import Theorems.hex_a5.hex_41.Thm_GlobalTheory_TateUnits_mem_intLoc_of_toCompl
import Theorems.hex_25.hex_b7.Thm_GlobalTheory_TateUnits_toCompl_mem_Ov_iff
import Theorems.hex_0e.hex_5f.Thm_GlobalTheory_TateUnits_ordW_inv
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_LFun_InertChart_toCompl_mem
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_51.hex_9d.Thm_GlobalTheory_ThK_mem_unitsAt
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateUnits
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnits
theorem _root_.solution (v : Pl F) (l : idelesAt E (evFin F v)) :
    l.1 ∈ unitsAt E v ↔ ordV v l = 0 := by
  rw [mem_unitsAt]
  constructor
  · rintro ⟨-, h1, h2⟩
    funext ⟨w, hw⟩
    have a := (toCompl_mem_Ov_iff l (mem_aboveF.1 hw)).1 (InertChart.toCompl_mem _ h1)
    have b := (toCompl_mem_Ov_iff l⁻¹ (mem_aboveF.1 hw)).1 (InertChart.toCompl_mem _ h2)
    rw [ordW_inv] at b
    change ordW (mem_aboveF.1 hw) l = 0
    omega
  · intro h
    have h0 : ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) = v), ordW hw l = 0 := fun w hw =>
      congrFun h ⟨w, mem_aboveF.2 hw⟩
    refine ⟨l.2, mem_intLoc_of_toCompl _ fun w hw => ?_, mem_intLoc_of_toCompl _ fun w hw => ?_⟩
    · exact (toCompl_mem_Ov_iff l hw).2 (h0 w hw).ge
    · refine (toCompl_mem_Ov_iff l⁻¹ hw).2 ?_
      rw [ordW_inv, h0 w hw]; exact le_refl _
end GlobalTheory.TateUnits
