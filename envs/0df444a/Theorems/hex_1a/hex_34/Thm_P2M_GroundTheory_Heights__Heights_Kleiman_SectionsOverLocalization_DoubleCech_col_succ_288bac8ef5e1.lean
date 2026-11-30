-- Prove2me | Theorems.hex_1a.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_succ_288bac8ef5e1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_succ_288bac8ef5e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:50.78977+00:00
-- url     : https://prove2.me/theorems/1a3417eb-a5a7-502f-a017-6b38560ec77b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col succ 288bac8ef5e1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col succ 28
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col succ 288bac8ef5e1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col succ 288bac8ef5e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L388-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L388-L424

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}
omit [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_succ_288bac8ef5e1 (hMJ : ∀ (J J' : Kleiman.Chart x) I, J.1 ⊆ J'.1 → M J I ≤ M J' I)
    (hM : ∀ J I, ¬ CellMeets y I → M J I = ⊥) {B : (∀ k, Finset (ι k)) → Submodule F Ω}
    (hcol : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → CellMeets y I → CechAugExact F (fun J => M J I) (B I))
    (p q : ℕ) :
    LinearMap.ker (DoubleCech.vD M hMJ q (p + 1)) = LinearMap.range (DoubleCech.vD M hMJ q p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«DoubleCech».«col_succ» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_succ_288bac8ef5e1
