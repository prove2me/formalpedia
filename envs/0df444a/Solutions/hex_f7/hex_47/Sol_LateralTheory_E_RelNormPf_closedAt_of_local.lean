-- Prove2me | solution 1 for LateralTheory.E.RelNormPf.closedAt_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:15.286162+00:00
-- url     : https://prove2.me/submissions/79d56acf-1baf-47c9-9104-66929ba032b3

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
import Theorems.hex_b4.hex_80.Thm_LateralTheory_E_RelNormPf_app_res_apply
import Theorems.hex_de.hex_0a.Thm_LateralTheory_E_RelNormPf_integral_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf
namespace LateralTheory.E.RelNormPf
theorem _root_.solution {X T : Scheme.{0}} (c : X ⟶ T) (hinj : ∀ W, Function.Injective (c.app W))
    (V : T.Opens) (hloc : ∀ x ∈ V, ∃ W, W ≤ V ∧ x ∈ W ∧ ClosedAt c W) : ClosedAt c V := by
  intro b hb
  choose W hWV hxW hW using fun x : V => hloc x.1 x.2
  choose a ha using fun x : V => hW x _ (integral_res c (hWV x) b hb)
  have hcomp : TopCat.Presheaf.IsCompatible T.sheaf.obj W a := by
    intro i j
    apply hinj
    have h1 := app_res_apply c (TopologicalSpace.Opens.infLELeft (W i) (W j)) (a i)
    have h2 := app_res_apply c (TopologicalSpace.Opens.infLERight (W i) (W j)) (a j)
    erw [h1, h2, ha, ha]
    simp only [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨s, hs, -⟩ := T.sheaf.existsUnique_gluing' W V (fun i => homOfLE (hWV i))
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) a hcomp
  refine ⟨s, X.sheaf.eq_of_locally_eq' (fun i => c ⁻¹ᵁ W i) (c ⁻¹ᵁ V)
    (fun i => homOfLE (c.preimage_mono (hWV i))) ?_ _ _ fun i => ?_⟩
  · intro z hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨c z, hz⟩, hxW ⟨c z, hz⟩⟩
  · have h1 := app_res_apply c (homOfLE (hWV i)) s
    erw [hs i, ha i] at h1
    exact h1.symm
end LateralTheory.E.RelNormPf
