-- Prove2me | solution 1 for Formalism.L2.SG.Pf.levelSubgroupNormalized_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:41.089969+00:00
-- url     : https://prove2.me/submissions/fcdb7fc1-3505-4ab1-b7c2-f18baf372f89

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_d7.hex_1b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_one
import Theorems.hex_45.hex_bf.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_one
import Theorems.hex_5e.hex_04.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_Z
import Theorems.hex_c8.hex_51.Thm_Formalism_L2_SG_Pf_unitaryCongruence_flagLevelCharacter_eq_psi_divN
import Theorems.hex_bb.hex_a4.Thm_Formalism_L2_SG_Pf_unitaryCongruence_cong_Kg
import Theorems.hex_f0.hex_0d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Afun_Kg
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
theorem _root_.solution (hK : AutKCompact) : X.LevelSubgroupNormalized := by
  have hg := modulus_g_ne_zero X
  obtain ⟨hfe, hfz, hbe, hbb⟩ := reference_frame_congruences X
  obtain ⟨hef, hz0, hbb'⟩ := X.vectorsInLattice
  have he0 : ∀ a, X.e0 a ∈ X.B.I.Lf := fun a => (hef a).1
  have hf0 : ∀ a, X.f0 a ∈ X.B.I.Lf := fun a => (hef a).2
  have hbw : ∀ i, X.bw i ∈ X.B.I.Lf := fun i => (hbb' i).1
  have hbwd : ∀ i, X.bwd i ∈ X.B.I.Lf := fun i => (hbb' i).2
  have hKg : ∀ x ∈ X.B.I.Kg X.B.g, x ∈ X.K2 ∧ X.chi2 x = 1 := by
    intro x hx
    have hx' : x ∈ X.B.I.Kset ∧ ∀ y ∈ X.B.I.Lf, ∃ z ∈ X.B.I.Lf,
        Matrix.mulVec (X.B.I.fmat x - 1) y = (X.B.g : TensorProduct X.B.I.F X.B.I.E (Af X.B.I.F)) • z := hx
    refine ⟨(⟨hx'.1, cong_Kg _ _ _ _ _ hx he0 hz0 hbw⟩ :
      x ∈ X.B.I.Kset ∧ K2cong X.B.I X.B.g X.e0 X.z0 X.bw x), ?_⟩
    show chi2f X.B.I X.psiEf X.B.g X.e0 X.f0 X.z0 X.bw X.bwd x = 1
    rw [flagLevelCharacter_eq_psi_divN]
    exact psi_Z _ _ X.psiEf_add X.psiEf_int hg (Afun_Kg _ _ _ _ _ _ _ hx he0 hf0 hz0 hbw hbwd hfe hfz hbb)
  have hsub : X.K2 ⊆ X.B.I.Kset := fun x hx => hx.1
  have hKgsub : X.B.I.Kg X.B.g ⊆ X.K2 := fun x hx => (hKg x hx).1
  have hopen : IsOpen (X.B.I.Kg X.B.g) := X.B.I.topf_open X.B.g (Nat.one_le_iff_ne_zero.2 hg)
  have hone : (1 : X.B.I.Gf) ∈ X.B.I.Kg X.B.g := by
    show (1 : X.B.I.Gf) ∈ X.B.I.Kset ∧ ∀ y ∈ X.B.I.Lf, ∃ z ∈ X.B.I.Lf,
      Matrix.mulVec (X.B.I.fmat 1 - 1) y = (X.B.g : TensorProduct X.B.I.F X.B.I.E (Af X.B.I.F)) • z
    refine ⟨K_one _, fun y _ => ⟨0, zero_mem _, ?_⟩⟩
    rw [fmat_one, sub_self, Matrix.zero_mulVec, smul_zero]
  refine ⟨hKg, fun x hx => hsub hx, ?_, ?_⟩
  · exact (hopen.measure_pos X.B.μf ⟨1, hone⟩).trans_le (measure_mono hKgsub)
  · exact (measure_mono hsub).trans_lt ((hK X.B.I).measure_lt_top)
end Formalism.L2.SG.Pf
