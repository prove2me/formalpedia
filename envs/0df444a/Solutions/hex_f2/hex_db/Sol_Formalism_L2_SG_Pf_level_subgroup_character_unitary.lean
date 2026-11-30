-- Prove2me | solution 1 for Formalism.L2.SG.Pf.level_subgroup_character_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:06:19.962163+00:00
-- url     : https://prove2.me/submissions/e4db4356-5115-45d8-a9e3-4bb0ec58ec5b

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_45.hex_bf.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_one
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_ff.hex_5a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_cong_mul
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_cong_inv
import Theorems.hex_07.hex_17.Thm_Formalism_L2_SG_Pf_unitaryCongruence_cong_one
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_ae.hex_01.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_mul_of_Z
import Theorems.hex_4e.hex_9d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_norm
import Theorems.hex_c8.hex_51.Thm_Formalism_L2_SG_Pf_unitaryCongruence_flagLevelCharacter_eq_psi_divN
import Theorems.hex_3a.hex_39.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Afun_mul
import Theorems.hex_36.hex_b6.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Afun_int
import Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_Pf_modulus_g_ne_zero
import Theorems.hex_50.hex_1f.Thm_Formalism_L2_SG_Pf_reference_frame_congruences

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : X.LevelSubgroupCharacter := by
  have hg := modulus_g_ne_zero X
  obtain ⟨hfe, hfz, hbe, hbb⟩ := reference_frame_congruences X
  obtain ⟨hef, hz0, hbb'⟩ := X.vectorsInLattice
  have he0 : ∀ a, X.e0 a ∈ X.B.I.Lf := fun a => (hef a).1
  have hf0 : ∀ a, X.f0 a ∈ X.B.I.Lf := fun a => (hef a).2
  have hbw : ∀ i, X.bw i ∈ X.B.I.Lf := fun i => (hbb' i).1
  have hbwd : ∀ i, X.bwd i ∈ X.B.I.Lf := fun i => (hbb' i).2
  unfold HidaSetting.LevelSubgroupCharacter HidaSetting.K2 HidaSetting.chi2 K2set
  refine ⟨⟨K_one _, cong_one _ _ _ _ _⟩, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hcx⟩ y ⟨hy, hcy⟩
    exact ⟨K_mul _ hx hy, cong_mul _ _ _ _ _ hx hcx hcy⟩
  · rintro x ⟨hx, hcx⟩
    exact ⟨K_inv _ hx, cong_inv _ _ _ _ _ hx hcx⟩
  · rintro x ⟨hx, hcx⟩ y ⟨hy, hcy⟩
    rw [flagLevelCharacter_eq_psi_divN, flagLevelCharacter_eq_psi_divN, flagLevelCharacter_eq_psi_divN]
    exact psi_mul_of_Z _ _ X.psiEf_add X.psiEf_int hg
      (Afun_mul _ _ _ _ _ _ _ hx hcx hcy hf0 hbwd hfe hfz hbe hbb)
  · rintro x ⟨hx, -⟩
    rw [flagLevelCharacter_eq_psi_divN]
    exact psi_norm _ _ X.psiEf_add X.psiEf_int hg (Afun_int _ _ _ _ _ _ hx he0 hf0 hz0 hbw hbwd)
end Formalism.L2.SG.Pf
