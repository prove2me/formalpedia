-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafSNext_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:03.15041+00:00
-- url     : https://prove2.me/submissions/e9f738a3-144c-4279-b61e-ea8707a6fdd4

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_9e.hex_f5.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_comp
import Theorems.hex_80.hex_bd.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_zero
import Theorems.hex_76.hex_1d.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_mv_opens
import Theorems.hex_c1.hex_55.Thm_LateralTheory_KummerTheory_FlasquePf_Flasque_of
import Theorems.hex_28.hex_37.Thm_LateralTheory_KummerTheory_GluePf_Glue_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution : LeafSNext := by
  intro R _ G _ X U V W h c hc
  have hT : V ⊔ (W ⊓ U) ≤ W := sup_le h inf_le_left
  have H : Set.range (X.homOfLE (inf_le_left : V ⊓ (W ⊓ U) ≤ V)) ⊆ Set.range (V.ι ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    rw [Scheme.homOfLE_apply']
    exact hp.2.2
  have hst : Sec.res (X.homOfLE (inf_le_left : V ⊓ (W ⊓ U) ≤ V)) c =
      Sec.res (X.homOfLE (inf_le_right : V ⊓ (W ⊓ U) ≤ W ⊓ U)) (0 : Sec G (W ⊓ U).toScheme) := by
    rw [← IsOpenImmersion.lift_fac (V.ι ⁻¹ᵁ U).ι (X.homOfLE _) H, res_comp, hc, res_zero, res_zero]
  obtain ⟨z, hz1, hz2⟩ := (LateralTheory.KummerTheory.GluePf.Glue_of R G _ _ _ _ (mv_opens V (W ⊓ U))).2 c 0 hst
  obtain ⟨c', hc'⟩ := LateralTheory.KummerTheory.FlasquePf.Flasque_of R G (X.homOfLE hT) z
  have hc'' : Sec.res (X.homOfLE hT) c' = z := hc'
  refine ⟨c', ?_, ?_⟩
  · have H2 : Set.range (W.ι ⁻¹ᵁ U).ι ⊆ Set.range (X.homOfLE (inf_le_left : W ⊓ U ≤ W)) := by
      rw [Scheme.Opens.range_ι]
      intro p hp
      have : p ∈ (X.homOfLE (inf_le_left : W ⊓ U ≤ W)).opensRange := by
        rw [Scheme.opensRange_homOfLE]; exact ⟨p.2, hp⟩
      exact this
    obtain ⟨m, hm⟩ : ∃ m, m ≫ X.homOfLE (inf_le_left : W ⊓ U ≤ W) = (W.ι ⁻¹ᵁ U).ι :=
      ⟨_, IsOpenImmersion.lift_fac _ _ H2⟩
    rw [← hm, res_comp, ← Scheme.homOfLE_homOfLE X (le_sup_right : W ⊓ U ≤ V ⊔ (W ⊓ U)) hT, res_comp, hc'',
      hz2, res_zero]
  · show Sec.res (X.homOfLE h) c' = c
    rw [← Scheme.homOfLE_homOfLE X (le_sup_left : V ≤ V ⊔ (W ⊓ U)) hT, res_comp, hc'', hz1]
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
