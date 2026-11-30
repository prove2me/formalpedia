-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.CharModel.isCond_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:16:28.51324+00:00
-- url     : https://prove2.me/submissions/d4a76248-670d-4b73-8a67-5b62743bbde7

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Theorems.hex_f3.hex_e2.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_levelLe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.Mem.Chr.CharModel
theorem _root_.solution {χ : HChar F} (h : ∀ v, χ.UnrAt v) : χ.IsCond ⊤ := by
  refine ⟨top_ne_bot, fun v n => ⟨fun _ hd => ?_, fun _ => (h v).levelLe n⟩⟩
  rw [Ideal.dvd_iff_le, top_le_iff] at hd
  exact v.isPrime.ne_top (top_le_iff.1 (hd ▸ Ideal.pow_le_self (Nat.succ_ne_zero n)))
end GlobalTheory.Mem.Chr.CharModel
