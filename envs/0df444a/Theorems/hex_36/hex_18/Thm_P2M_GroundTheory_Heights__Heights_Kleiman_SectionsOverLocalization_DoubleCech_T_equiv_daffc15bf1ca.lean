-- Prove2me | Theorems.hex_36.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_T_equiv_daffc15bf1ca
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_T_equiv_daffc15bf1ca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:50.133811+00:00
-- url     : https://prove2.me/theorems/361843e5-6ebb-53aa-a9ed-84f90fc3001b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech T equiv daffc15bf1ca: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech T equiv daff
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech T equiv daffc15bf1ca construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech T equiv daffc15bf1ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L450-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L450-L452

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_T_equiv_daffc15bf1ca (T : Kleiman.SubSystem F x Ω) (n : ℕ) :
    Nonempty (T.H n ≃ₗ[F] Staircase.H (fun p => Kleiman.Cech.d (fun J => ↥(T.sub J)) T.res p) n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«DoubleCech».«T_equiv» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_T_equiv_daffc15bf1ca
