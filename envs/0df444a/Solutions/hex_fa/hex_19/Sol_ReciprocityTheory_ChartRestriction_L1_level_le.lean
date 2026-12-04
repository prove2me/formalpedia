-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.level_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:40.114854+00:00
-- url     : https://prove2.me/submissions/688fe99c-4915-41b8-94da-aaaf4a286965

import Mathlib
import Definitions.hex_c7.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnLat
import Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
import Definitions.hex_dc.hex_48.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTwo
import Definitions.hex_27.hex_9b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KapUnit
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
import Definitions.hex_ac.hex_12.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgLevel
import Theorems.hex_43.hex_4c.Thm_ReciprocityTheory_ChartRestriction_L1_half_cubic
import Theorems.hex_9a.hex_3f.Thm_ReciprocityTheory_ChartRestriction_L1_half_prod_norm
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_8b.hex_3c.Thm_Formalism_L2_Th1_F_kerRepsCard
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist
import Theorems.hex_19.hex_70.Thm_ReciprocityTheory_ChartRestriction_L1_curve_law
import Theorems.hex_53.hex_e1.Thm_ReciprocityTheory_ChartRestriction_L1_gauss_bound
import Theorems.hex_4b.hex_9b.Thm_ReciprocityTheory_ChartRestriction_L1_gauss_unit
import Theorems.hex_b5.hex_58.Thm_ReciprocityTheory_ChartRestriction_L1_good_lattice
import Theorems.hex_58.hex_c8.Thm_ReciprocityTheory_ChartRestriction_L1_integralPS_iff_mv
import Theorems.hex_a6.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_integral_of_sq_eq
import Theorems.hex_99.hex_99.Thm_ReciprocityTheory_ChartRestriction_L1_kap_unit
import Theorems.hex_f2.hex_16.Thm_ReciprocityTheory_ChartRestriction_L1_mulN_integral
import Theorems.hex_23.hex_37.Thm_ReciprocityTheory_ChartRestriction_L1_mult_unique
import Theorems.hex_79.hex_aa.Thm_ReciprocityTheory_ChartRestriction_L1_norm_natCast_Cl_of_not_dvd
import Theorems.hex_74.hex_5a.Thm_ReciprocityTheory_ChartRestriction_L1_norm_sub_le_max_Cl
import Theorems.hex_25.hex_7d.Thm_ReciprocityTheory_ChartRestriction_L1_shortW_intModel
import Theorems.hex_49.hex_51.Thm_ReciprocityTheory_ChartRestriction_L1_sq_formula
import Theorems.hex_81.hex_d4.Thm_ReciprocityTheory_ChartRestriction_L1_unit_coeff_mul
import Theorems.hex_41.hex_71.Thm_ReciprocityTheory_ChartRestriction_L1_unit_coeff_of_sq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (L : PeriodPair) (l : ℕ) [Fact l.Prime] (hl : 5 ≤ l) (ι : ℂ ≃+* ℂ_[l])
    (g2 g3 : ℂ_[l]) (hg : IsGoodModel l L ι g2 g3) :
    ∃ i, i ≤ l ^ 2 ∧ ‖coeff i ((uSer g2 g3).subst (C (l : ℂ_[l]) * lgS g2 g3))‖ = 1 := by
  have hlp : l.Prime := Fact.out
  have hl2 : l ≠ 2 := by omega
  obtain ⟨L', hM, -⟩ := good_lattice l L ι g2 g3 hg
  obtain ⟨-, -, h2, h3, hΔ, -⟩ := hg
  have h22 : ‖(2 : ℂ_[l])‖ = 1 := by
    have := norm_natCast_Cl_of_not_dvd (l := l) (n := 2)
      (fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).1 h))
    simpa using this
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hlp.ne_zero
  have hst : F.MulStable L' (l : ℂ) := fun ω hω => by
    have := L'.lattice.smul_mem (l : ℤ) hω
    simpa using this
  obtain ⟨S, hS⟩ := F.kerRepsExist L' (l : ℂ) hl0 hst
  have hcard : S.card + 1 = l ^ 2 := by
    have := F.kerRepsCard L' (l : ℂ) S hl0 hst hS
    rw [Complex.normSq_natCast] at this
    have h' : ((S.card + 1 : ℕ) : ℝ) = ((l ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [this]
      ring
    exact_mod_cast h'
  obtain ⟨U, hU0, hUi, hsq⟩ := sq_formula l hl2 L' ι g2 g3 hM l hlp.pos S hS
  obtain ⟨e', he'0, he'i, he'l⟩ := mulN_integral (curve_law g2 g3 h2 h3 h22) l
  have hee : e' = (uSer g2 g3).subst (C (l : ℂ_[l]) * lgS g2 g3) :=
    mult_unique g2 g3 _ e' he'0 he'l
  rw [← hee] at hsq ⊢
  obtain ⟨hAi, hA0, -⟩ :=
    A.bridgeCurve ℂ_[l] (A.shortW g2 g3) (shortW_intModel g2 g3 h2 h3 h22)
  have hAi' : IntegralPS (A.xS (A.shortW g2 g3)) := (integralPS_iff_mv _).2 hAi
  have hGi := integral_of_sq_eq he'i he'0 hUi hU0 hsq
  have hb := gauss_bound S (fun P => ι (L'.weierstrassP P)) _ hAi' hA0 _ hGi
  obtain ⟨he1, hκ⟩ := kap_unit g2 g3 _ h2 h3 hΔ h22 (half_cubic l L' ι g2 g3 hM)
  have hp := half_prod_norm l hl2 L' ι g2 g3 hM S hS hκ
  have hle : ‖(l : ℂ_[l]) ^ 2‖ * ∏ P ∈ S, ‖ι (L'.weierstrassP (L'.ω₁ / 2)) - ι (L'.weierstrassP P)‖
      ≤ ‖(l : ℂ_[l]) ^ 2‖ * ∏ P ∈ S, max 1 ‖ι (L'.weierstrassP P)‖ := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod (fun P _ => norm_nonneg _) fun P _ => ?_
    exact (norm_sub_le_max_Cl l _ _).trans (max_le_max he1 le_rfl)
  rw [hp] at hle
  obtain ⟨i, hi, hi1⟩ := unit_coeff_mul hUi hGi (by rw [hU0, norm_one]) _
    (gauss_unit S (fun P => ι (L'.weierstrassP P)) _ hAi' hA0 _ (le_antisymm hb hle))
  refine unit_coeff_of_sq he'i (l ^ 2) ⟨i + 2, by omega, ?_⟩
  rw [hsq, mul_assoc, coeff_X_pow_mul]
  exact hi1
end ReciprocityTheory.ChartRestriction.L1
