-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.charGrp_eval_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:14.766758+00:00
-- url     : https://prove2.me/submissions/0ba7c12d-de7e-4910-b1ef-849621b93a12

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_1c.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_MemZmultiplesOfAddOrderOf
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Theorems.hex_8e.hex_9d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_charGrp_eval_injective
import Theorems.hex_6c.hex_ba.Thm_ReciprocityTheory_Coh_zHat_holds
import Theorems.hex_8d.hex_2b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RationalModIntegerChains_qz_torsion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh ReciprocityTheory.Gal Function
noncomputable section
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (s : G)
    (hs : IsZHat G s) : Bijective fun χ : charGrp G => χ.1 (Additive.ofMul s) := by
  refine ⟨charGrp_eval_injective G s hs.1, fun (q : (trivRep G QZ).V) => ?_⟩
  obtain ⟨⟨e, he⟩, -⟩ := zHat_holds ℤ G s hs (trivRep G QZ) RationalModIntegerChains.qz_torsion
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Submodule.Quotient.mk q))
  have h := he c
  rw [hc, e.apply_symm_apply] at h
  obtain ⟨m, hm⟩ := (Submodule.Quotient.eq _).1 h
  have hm' : 0 = q - c.1 s := by rw [← hm]; exact (sub_self m).symm
  exact ⟨oneCocycleEquivCharacters G c, (sub_eq_zero.1 hm'.symm).symm⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
