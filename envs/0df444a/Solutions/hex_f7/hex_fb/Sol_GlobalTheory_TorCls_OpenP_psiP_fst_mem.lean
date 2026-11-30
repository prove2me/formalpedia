-- Prove2me | solution 1 for GlobalTheory.TorCls.OpenP.psiP_fst_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:50.273016+00:00
-- url     : https://prove2.me/submissions/aa08ede2-95a1-4e7f-9888-ca4425ddd4f6

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Theorems.hex_ad.hex_5a.Thm_GlobalTheory_TorCls_OpenP_mem_range_map_of_entries
import Theorems.hex_98.hex_99.Thm_GlobalTheory_TorCls_OpenP_scalar_one_entry
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.OpenP
namespace GlobalTheory.TorCls.OpenP
theorem _root_.solution (p : ℕ) [Fact p.Prime] (G : HTGroup p) (z : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ)
    (h1 : ‖(z.2 : ℚ_[p])‖ ≤ 1) (h2 : ‖((z.2⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1) :
    (psiP G z).1 ∈ GlobalTheory.LKLoc.Kint p (Q0 p) 1 1 := by
  have hfst : (psiP G z).1 = GeneralLinearGroup.scalar (Fin 1) (Units.map (algebraMap ℚ_[p] (Qr p 1)).toMonoidHom z.2) := rfl
  have hmem : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] (Qr p 1) a ∈ GlobalTheory.LKLoc.intR p (Q0 p) 1 := by
    intro a ha
    show ((algebraMap ℚ_[p] (Qr p 1) a : Qr p 1) : PadicAlgCl p) ∈ ReciprocityTheory.DiscreteGroups.LocalClassField.Obar p
    rw [ReciprocityTheory.DiscreteGroups.LocalClassField.mem_Obar_iff, IntermediateField.coe_algebraMap_apply, PadicAlgCl.norm_extends]
    exact ha
  refine mem_range_map_of_entries _ _ (fun i j => ?_) (fun i j => ?_)
  · rw [hfst, scalar_one_entry]; exact hmem _ h1
  · rw [hfst, ← map_inv, scalar_one_entry, ← map_inv]; exact hmem _ h2
end GlobalTheory.TorCls.OpenP
