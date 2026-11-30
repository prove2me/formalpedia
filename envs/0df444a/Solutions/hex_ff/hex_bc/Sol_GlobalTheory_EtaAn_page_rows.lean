-- Prove2me | solution 1 for GlobalTheory.EtaAn.page_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:08.17164+00:00
-- url     : https://prove2.me/submissions/e5cfe4bd-22fe-48a8-8380-4eb6d49cc4c3

import Mathlib
import Definitions.hex_cb.hex_43.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_HalfNorm
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PageRows
import Theorems.hex_b1.hex_34.Thm_Formalism_BasicNotions_Host_four_ord_le_condN
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_7c.hex_89.Thm_Formalism_L2_Pj_hostSize_f
import Theorems.hex_14.hex_ec.Thm_Formalism_L2_Pj_host_m_pow_four_le_f
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaAn
namespace GlobalTheory.EtaAn
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (CA : ℝ), WeightAlgebra.ParA large₂ CA → SizesAt large₂ → 2 ≤ large₂.sc.L ∧ Real.log D.R.r ≤ large₂.sc.L ∧ Real.log D.host.rdE ≤ 2 * large₂.sc.L ∧ Real.log D.R.f ≤ 2 * large₂.sc.L ∧ (∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) ∧ 16 ≤ D.R.f := by
  intro D large₂ CA hA hS
  have hm4 := host_m_pow_four_le_f hS
  rw [hostSize_f] at hm4
  have hm2 := D.R.two_le_m
  have h16 : 16 ≤ D.R.f := by
    have : 2 ^ 4 ≤ D.R.m ^ 4 := Nat.pow_le_pow_left hm2 4
    omega
  have hC : SizeCond large₂ := hS.2.2.2.2.2.1
  have hQ : SizeQD large₂ := hS.2.2.2.2.2.2.1
  have hrd1 : 1 ≤ D.host.rdE := hQ.2.2.2.2.2.2.1
  have hrd2 : D.host.rdE ≤ (D.host.QS : ℝ) / 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d) := hQ.2.2.2.2.2.2.2
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hqd : (1 : ℝ) ≤ (D.host.q : ℝ) * D.host.d := by
    have h0 : D.host.q * D.host.d ≠ 0 := by
      intro h
      have h' : (D.host.q : ℝ) * D.host.d = 0 := by exact_mod_cast h
      rw [h', Real.sqrt_zero, mul_zero] at hrd2
      linarith
    have : 1 ≤ D.host.q * D.host.d := Nat.one_le_iff_ne_zero.mpr h0
    exact_mod_cast this
  have hsq : Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤ (D.host.q : ℝ) * D.host.d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hc : szCond large₂ = (D.host.QS : ℝ) * ((D.host.q : ℝ) * D.host.d) := by
    unfold szCond; ring
  have hfn : (D.R.f : ℝ) = 2 * D.R.n := by unfold Ranks.f; push_cast; ring
  have hfc : (D.R.f : ℝ) ≤ szCond large₂ := by
    have h4 : ((4 * D.R.n : ℕ) : ℝ) ≤ ((D.host.QS * D.host.q * D.host.d : ℕ) : ℝ) := Nat.cast_le.2 D.host.four_ord_le_condN
    push_cast at h4
    rw [hc, hfn]; nlinarith
  have hrc : D.host.rdE ≤ szCond large₂ := by
    rw [hc]
    have : (D.host.QS : ℝ) / 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤
        (D.host.QS : ℝ) / 2 * ((D.host.q : ℝ) * D.host.d) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h0 : 0 ≤ (D.host.QS : ℝ) * ((D.host.q : ℝ) * D.host.d) := by positivity
    nlinarith
  have hf1 : (1 : ℝ) ≤ D.R.f := by linarith
  have hc1 : 1 ≤ szCond large₂ := le_trans hf1 hfc
  have hrt : D.R.r + 5 ≤ D.R.t := D.R.rank_add_five_le
  have hr1 : 1 ≤ D.R.r := by
    have := D.R.m_add_three_le_k
    unfold Ranks.r; omega
  have ht3 : (3 : ℝ) ≤ D.R.t := by
    have : 3 ≤ D.R.t := by omega
    exact_mod_cast this
  have hrt' : (D.R.r : ℝ) ≤ D.R.t := by
    have : D.R.r ≤ D.R.t := by omega
    exact_mod_cast this
  have hr1' : (1 : ℝ) ≤ D.R.r := by exact_mod_cast hr1
  have hlt : 1 ≤ Real.log D.R.t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlc : 0 ≤ Real.log (szCond large₂) := Real.log_nonneg hc1
  have hmain : 36 * Real.log (szCond large₂) + 150 * Real.log D.R.t ≤ large₂.sc.L / 2 := by
    have h1 : Real.sqrt large₂.sc.b = Real.exp (large₂.sc.L / 2) := by
      unfold Scale.b
      rw [Real.exp_half]
    have h2 : szCond large₂ ^ 36 * (D.R.t : ℝ) ^ 150 ≤ Real.exp (large₂.sc.L / 2) := h1 ▸ hC
    have hp : 0 < szCond large₂ ^ 36 := by positivity
    have hp' : 0 < (D.R.t : ℝ) ^ 150 := by positivity
    have h3 := Real.log_le_log (mul_pos hp hp') h2
    rw [Real.log_exp, Real.log_mul hp.ne' hp'.ne', Real.log_pow, Real.log_pow] at h3
    exact_mod_cast h3
  have a1 : Real.log D.R.r ≤ Real.log D.R.t := Real.log_le_log (by linarith) hrt'
  have a2 : Real.log D.host.rdE ≤ Real.log (szCond large₂) := Real.log_le_log (by linarith) hrc
  have a3 : Real.log D.R.f ≤ Real.log (szCond large₂) := Real.log_le_log (by linarith) hfc
  refine ⟨by linarith, by linarith, by linarith, by linarith, hA.2.2.2.2.1, h16⟩
end GlobalTheory.EtaAn
