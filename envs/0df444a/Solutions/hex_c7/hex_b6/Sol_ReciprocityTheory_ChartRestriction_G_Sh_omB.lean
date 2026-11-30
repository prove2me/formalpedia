-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Sh.omB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:52:33.137996+00:00
-- url     : https://prove2.me/submissions/dab65e25-808d-4aff-8dc0-1f847dd966ec

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_05.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_OmBStatement
import Theorems.hex_6c.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_add_eq_of_lt
import Theorems.hex_ca.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_coeff_eq_zero_of_symm
import Theorems.hex_ea.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_coeff_expComp_gap
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_coeff_subst_gap
import Theorems.hex_f0.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_div_eq_coe
import Theorems.hex_5e.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_eq_of_nonneg_add
import Theorems.hex_ae.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_exists_real
import Theorems.hex_89.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_factorization_factorial_self
import Theorems.hex_de.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_natCast_eq_factorization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.Sh
open ReciprocityTheory.PGsh
noncomputable section
private theorem key {C : Type} [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ))
    (lg P : PowerSeries C) (Ω b : C) (M : ℕ) (hM : 2 ≤ M) (β φ r : ℝ) (hβ : 0 < β)
    (hb : v b = β) (hfac : v (M.factorial : C) = φ) (hr : v Ω = r) (hrβ : r < β)
    (hl0 : PowerSeries.coeff 0 lg = 0) (hl1 : PowerSeries.coeff 1 lg = 1)
    (hlg : ∀ j, 2 ≤ j → j < M → PowerSeries.coeff j lg = 0)
    (hsub : PowerSeries.subst P lg = b • lg) (hP0 : PowerSeries.coeff 0 P = 0)
    (hP1 : PowerSeries.coeff 1 P = b) (hPg : ∀ j, 2 ≤ j → j < M → PowerSeries.coeff j P = 0)
    (hu : v (PowerSeries.coeff M P) = 0) (hint : PsIsInt v (expComp Ω lg)) :
    r - β = M * r - φ := by
  have hc := PowerSeriesCoeffGaps.coeff_subst_gap lg P M hM b hl0 hl1 hlg hP0 hP1 hPg
  rw [hsub, PowerSeries.coeff_smul, smul_eq_mul] at hc
  have hu' : PowerSeries.coeff M P = PowerSeries.coeff M lg * (b + -b ^ M) := by
    linear_combination -hc
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hvb : v (-b ^ M) = ((M * β : ℝ) : WithTop ℝ) := by
    rw [v.map_neg, v.map_pow, hb, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hd : v (b + -b ^ M) = β := PowerSeriesCoeffGaps.add_eq_of_lt v hb hvb (by nlinarith)
  have hk0 : PowerSeries.coeff M lg ≠ 0 := by
    intro h0
    rw [hu', h0, zero_mul, v.map_zero] at hu
    exact WithTop.top_ne_zero hu
  obtain ⟨s, hs⟩ := PowerSeriesCoeffGaps.exists_real v hk0
  have hs' : s = -β := by
    rw [hu', v.map_mul, hs, hd, ← WithTop.coe_add] at hu
    have := WithTop.coe_eq_zero.mp hu
    linarith
  have hI := hint M
  unfold IsIntV at hI
  rw [PowerSeriesCoeffGaps.coeff_expComp_gap Ω lg M hM hl0 hl1 hlg] at hI
  have hx : v (Ω * PowerSeries.coeff M lg) = ((r + -β : ℝ) : WithTop ℝ) := by
    rw [v.map_mul, hr, hs, hs', WithTop.coe_add]
  have hy : v (Ω ^ M / (M.factorial : C)) = ((M * r - φ : ℝ) : WithTop ℝ) :=
    PowerSeriesCoeffGaps.div_eq_coe v (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))
      (by rw [v.map_pow, hr, ← WithTop.coe_nsmul, nsmul_eq_mul]) hfac
  have := PowerSeriesCoeffGaps.eq_of_nonneg_add v (by linarith) hx hy hI
  linarith
end
end ReciprocityTheory.ChartRestriction.G.Sh
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh
open ReciprocityTheory.PGsh
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Sh
theorem _root_.solution : OmBStatement := by
  intro C _ _ _ v p hp hp5 hp1 lg P Ω π hπ hl0 hl1 hsym _ hsub hP0 hP1 hPg hu hΩ hint hle
  have hM : 2 ≤ p := hp.two_le
  obtain ⟨r, hr⟩ := PowerSeriesCoeffGaps.exists_real v hΩ
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hrle : r ≤ 1 / ((p : ℝ) - 1) := by rw [hr] at hle; exact_mod_cast hle
  have hlt : 1 / ((p : ℝ) - 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hfac : v ((p.factorial : ℕ) : C) = (((1 : ℕ) : ℝ) : WithTop ℝ) := by
    rw [PowerSeriesCoeffGaps.natCast_eq_factorization v hp hp1 (Nat.factorial_ne_zero _),
      PowerSeriesCoeffGaps.factorization_factorial_self hp]
  have e := key v lg P Ω π p hM (1 / 2) ((1 : ℕ) : ℝ) r (by norm_num) hπ hfac hr (by linarith)
    hl0 hl1 (PowerSeriesCoeffGaps.coeff_eq_zero_of_symm lg p hM hsym) hsub hP0 hP1 hPg hu hint
  rw [hr]
  congr 1
  push_cast at e
  rw [eq_div_iff (ne_of_gt (by linarith))]
  linear_combination -2 * e
end ReciprocityTheory.ChartRestriction.G.Sh
