-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrob.frob_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:34:37.984103+00:00
-- url     : https://prove2.me/submissions/b32d10e9-a019-492a-8879-a7e3680e0b2c

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
import Theorems.hex_96.hex_a2.Thm_Formalism_L2_KerInert_RepFrob_nK
import Theorems.hex_d6.hex_8d.Thm_Formalism_L2_KerInert_RepFrob_eq_one_of_root
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_67.hex_0b.Thm_Formalism_L2_G_Pend_exists_coprime_pow_eq_one
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert.RepFrob
theorem _root_.solution {σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p} (hσ : Formalism.InvariantFactorPaths.G7.UnrOK (MaximalUnramifiedExtension p) p σ) (y : Formalism.MainNotions.FormalGroupSystem.kb p) :
    σ (wK p (WittVector.teichmuller p y)) = wK p (WittVector.teichmuller p y) ^ p := by
  by_cases hy : y = 0
  · rw [hy, WittVector.teichmuller_zero, map_zero, map_zero, zero_pow hp.out.ne_zero]
  obtain ⟨m, hm, hc, h1⟩ := Formalism.L2.G.Pend.exists_coprime_pow_eq_one p hy
  set a : MaximalUnramifiedExtension p := wK p (WittVector.teichmuller p y) with ha
  have ham : a ^ m = 1 := by rw [ha, ← map_pow, ← map_pow, h1, map_one, map_one]
  have hσm : (σ a) ^ m = 1 := by rw [← map_pow, ham, map_one]
  have hz : (a : ℂ_[p]) ^ m = 1 := by
    have := congrArg (fun z : MaximalUnramifiedExtension p => (z : ℂ_[p])) ham
    push_cast at this; exact this
  have hcz : ((σ a : MaximalUnramifiedExtension p) : ℂ_[p]) ^ m = 1 := by
    have := congrArg (fun z : MaximalUnramifiedExtension p => (z : ℂ_[p])) hσm
    push_cast at this; exact this
  have hnz : ‖(a : ℂ_[p])‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
  have ha0 : (a : ℂ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnz; exact zero_ne_one hnz
  have hb : ‖((σ a - a ^ p : MaximalUnramifiedExtension p) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := hσ.2.2.2.2 a (by rw [nK, hnz])
  set u : ℂ_[p] := ((σ a : MaximalUnramifiedExtension p) : ℂ_[p]) * ((a : ℂ_[p]) ^ p)⁻¹ with hu
  have hap0 : (a : ℂ_[p]) ^ p ≠ 0 := pow_ne_zero _ ha0
  have hum : u ^ m = 1 := by
    rw [hu, mul_pow, hcz, inv_pow, ← pow_mul, mul_comm p m, pow_mul, hz, one_pow, inv_one, mul_one]
  have hu1 : ‖u - 1‖ < 1 := by
    have e : u - 1 = ((σ a - a ^ p : MaximalUnramifiedExtension p) : ℂ_[p]) * ((a : ℂ_[p]) ^ p)⁻¹ := by
      rw [hu]; push_cast; field_simp
    rw [e, norm_mul, norm_inv, norm_pow, hnz, one_pow, inv_one, mul_one]
    exact lt_of_le_of_lt hb (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have hu' := eq_one_of_root hc hum hu1
  apply Subtype.ext
  have e2 : ((σ a : MaximalUnramifiedExtension p) : ℂ_[p]) = u * (a : ℂ_[p]) ^ p := by rw [hu]; field_simp
  rw [e2, hu', one_mul]
  push_cast
  rfl
end Formalism.L2.KerInert.RepFrob
