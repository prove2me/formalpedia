-- Prove2me | solution 1 for GlobalTheory.EX.thinChoice_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:00.149878+00:00
-- url     : https://prove2.me/submissions/742eeb00-35ce-4ecb-a30f-1d1b04ce308c

import Mathlib
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_88.hex_65.Def_Development_AutomorphicArithmetic_MeanSquareBounds_Thin
import Definitions.hex_a5.hex_da.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SmallZeros
import Definitions.hex_ed.hex_d9.Def_Development_AutomorphicArithmetic_ConductorsKronecker_realClass
import Definitions.hex_73.hex_2d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_OddQSLe
import Definitions.hex_77.hex_1f.Def_Development_AutomorphicArithmetic_CharacterBoxes_ThinChoice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_16.Thm_GlobalTheory_EX_thinScales_iff_hostBound
import Theorems.hex_cf.hex_c3.Thm_PI_EF_ctr_im
import Theorems.hex_1f.hex_21.Thm_PI_EF_ctr_re
import Theorems.hex_b7.hex_d8.Thm_QH_small_zeros
import Theorems.hex_24.hex_25.Thm_QH_thin
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_cb.Thm_UpperTheory_GL_oddQS_le
import Theorems.hex_e6.hex_83.Thm_UpperTheory_GL_realClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.EF.ctr_im
attribute [local simp] PI.EF.ctr_re
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
section
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
namespace QH
private theorem gauss_sum_function_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    Formalism.HC.An.gChi χ y = G0 χ y := by
  have hmax : ∀ n ∈ Icc 1 ⌊y⌋₊, max (y / n - 1) 0 = y / n - 1 := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hy : 0 ≤ y := by
      by_contra hc
      rw [Nat.floor_of_nonpos (le_of_lt (not_le.1 hc))] at h2
      omega
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).1 h2
    have : 1 ≤ y / n := (one_le_div hn0).2 hny
    exact max_eq_left (by linarith)
  unfold Formalism.HC.An.gChi G0
  by_cases h : χ = 1
  · rw [if_pos h, if_pos h]
    unfold Formalism.HC.An.G G1
    rw [Finset.sum_congr rfl fun n hn => by rw [hmax n hn]]
  · rw [if_neg h, if_neg h]
    unfold Formalism.HC.An.sumLamChi Gchi Formalism.HC.An.logDerivativeAtOne logDerivLAtOne
    rw [Finset.sum_congr rfl fun n hn => by rw [hmax n hn]]
private theorem isReal_of_sq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h2 : χ ^ 2 = 1) (a : ZMod N) :
    (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.2 h2 a with h | h | h <;> simp [h]
end QH
end
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.EX
end GlobalTheory.EX
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : ThinChoice := by
  intro eps he _
  refine ⟨1 / 2, by norm_num, fun Co => ?_⟩
  obtain ⟨c₁, hc₁, hsm⟩ := QH.small_zeros ⌈8 * Co ^ 2⌉₊
  obtain ⟨x₀, hx₀⟩ := QH.thin eps 3 (1 / 2) (min (1 / 400) c₁) he (by norm_num) (by norm_num) (lt_min (by norm_num) hc₁)
  refine ⟨x₀, ?_⟩
  intro s R H hs hx _ ho hQ hlog hbox
  subst hs
  rw [thinScales_iff_hostBound]
  intro N _ χ hχ y hy
  have hB := UpperTheory.GL.oddQS_le H.toHostRaw Co ho hQ
  obtain ⟨hdvd, hcl⟩ := UpperTheory.GL.realClass H.toHostRaw N χ hχ
  have hp : χ.IsPrimitive := hχ.choose_spec.1
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [QH.gauss_sum_function_eq]
  refine hx₀ s.x hx N χ hp ?_ ?_ y hy
  · refine le_trans ?_ hlog
    refine Real.log_le_log (by exact_mod_cast hN0) ?_
    exact_mod_cast (Nat.le_of_dvd H.condN_pos hdvd : N ≤ H.QS * H.q * H.d)
  · intro h2 h1 β hb1 hb2
    have hr := QH.isReal_of_sq χ h2
    rcases hcl hr with hN | hqd
    · have hle : N ≤ 8 * ordCompl[2] H.QS :=
        Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.ordCompl_pos 2 H.QS_pos.ne')) hN
      have hle' : N ≤ ⌈8 * Co ^ 2⌉₊ := by
        have a1 : (N : ℝ) ≤ 8 * ((ordCompl[2] H.QS : ℕ) : ℝ) := by exact_mod_cast hle
        have a2 : (N : ℝ) ≤ (⌈8 * Co ^ 2⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil (8 * Co ^ 2))
        exact_mod_cast a2
      refine hsm N χ hle' h1 β ?_ hb2
      have := min_le_right (1 / 400 : ℝ) c₁
      linarith
    · refine hbox N χ hχ hr hqd β ?_ hb2
      have := min_le_left (1 / 400 : ℝ) c₁
      linarith
end GlobalTheory.EX
