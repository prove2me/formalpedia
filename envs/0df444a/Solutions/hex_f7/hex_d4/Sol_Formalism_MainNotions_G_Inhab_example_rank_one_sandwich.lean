-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.example_rank_one_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:15.761259+00:00
-- url     : https://prove2.me/submissions/bfd409ff-f3e4-4b49-ab4d-b711657bf44c

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Theorems.hex_69.hex_96.Thm_Formalism_MainNotions_G_Inhab_finrank_oneG
import Theorems.hex_f0.hex_19.Thm_Formalism_MainNotions_G_Inhab_example_dual_module_eq_span_one
import Theorems.hex_dc.hex_4b.Thm_Formalism_MainNotions_G_Inhab_example_module_eq_span_one
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) :
    (gat1 h).M = (gat1 h).Mna ∧ (gat1 h).d = 1 ∧ (gat1 h).dna = 1 ∧ (gat1 h).Sandwich := by
  have hM := example_module_eq_span_one h
  have hN := example_dual_module_eq_span_one h
  refine ⟨hM.trans hN.symm, ?_, ?_, ?_, ?_⟩
  · unfold GAtP.d; rw [hM]; exact finrank_oneG h
  · unfold GAtP.dna; rw [hN]; exact finrank_oneG h
  · rw [hM, hN]
    show Submodule.map (((p : (gat1 h).O) ^ 0) • LinearMap.id) _ ≤ _
    rw [pow_zero, one_smul, Submodule.map_id]
  · rw [hM, hN]
end Formalism.MainNotions.G.Inhab
