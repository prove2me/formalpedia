-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_aug_chain_a3a05143ca19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:56.380906+00:00
-- url     : https://prove2.me/submissions/aacad7a9-6042-4a1a-9027-0b07706aca45

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace DoubleCech
theorem _root_.solution (hMJ : ∀ (J J' : Kleiman.Chart x) I, J.1 ⊆ J'.1 → M J I ≤ M J' I)
    (T : Kleiman.SubSystem F x Ω) (hrow : ∀ J, CellAugExact F y (M J) ((T.sub J).restrictScalars F)) (p : ℕ) :
    (DoubleCech.aug y T M hrow (p + 1)).comp (Kleiman.Cech.d (fun J => ↥(T.sub J)) T.res p) =
      (DoubleCech.vD M hMJ 0 p).comp (DoubleCech.aug y T M hrow p) := by
  classical
  refine LinearMap.ext fun t => Subtype.ext (funext fun J => funext fun c => ?_)
  change (if CellMeets y c.1 then ((Kleiman.Cech.d (fun J => ↥(T.sub J)) T.res p t J : ↥(T.sub J.1)) : Ω) else 0) =
    DoubleCech.vert F K ι Ω x 0 p (fun J c => if CellMeets y c.1 then (t J : Ω) else 0) J c
  rw [DoubleCech.vert_apply, Kleiman.Cech.d_apply]
  by_cases h : CellMeets y c.1
  · simp only [h, if_true, Submodule.coe_sum]
    rfl
  · simp [h]
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
