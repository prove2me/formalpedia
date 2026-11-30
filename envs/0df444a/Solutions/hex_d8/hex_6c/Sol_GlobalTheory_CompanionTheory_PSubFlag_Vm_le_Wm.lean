-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PSubFlag.Vm_le_Wm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:03:58.667584+00:00
-- url     : https://prove2.me/submissions/aecee68d-a2a2-4e52-8bec-ca0efce65450

import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Theorems.hex_f5.hex_8b.Thm_GlobalTheory_CompanionTheory_PSubFlag_mem_Vm
import Theorems.hex_d0.hex_11.Thm_GlobalTheory_CompanionTheory_PSubFlag_mem_Wm
import Theorems.hex_05.hex_bd.Thm_GlobalTheory_CompanionTheory_PSubFlag_Pp_Pm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PSubFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.PSubFlag
theorem _root_.solution (hA : IsGrad ε A) : Vm A ≤ Wm A := by
  intro x hx
  obtain ⟨z, rfl⟩ := mem_Vm.1 hx
  rw [mem_Wm, Matrix.mulVec_mulVec, Pp_Pm hA, Matrix.zero_mulVec]
end GlobalTheory.CompanionTheory.PSubFlag
