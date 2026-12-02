-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.up_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:51.550972+00:00
-- url     : https://prove2.me/submissions/4c061cc1-6e9d-40f0-bed7-32b68e571ca9

import Definitions.hex_4a.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UpSiegel
import Definitions.hex_b4.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SumLogHeightUpperBound
import Theorems.hex_3e.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_upB_nonneg
import Theorems.hex_95.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_delc_le_del
import Theorems.hex_5b.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_irreducible_factor_height_bound
import Theorems.hex_2c.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_up_cauchy
import Theorems.hex_9a.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_up_count
import Theorems.hex_28.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_up_siegel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (hLAM : d.HtLAM) (F : ι → KTp K d.D d.N)
    (hF : ∀ c, algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (F c) = d.fZ h c) (c : ι) :
    ReciprocityTheory.MultiplicativeHeights.h0 (F c) ≤ (d.D + 2) * d.delc c * d.upB := by
  have hB := d.upB_nonneg hd
  by_cases hpos : ReciprocityTheory.MultiplicativeHeights.h0 (F c) ≤ 0
  · exact hpos.trans (by positivity)
  replace hpos := not_le.mp hpos
  obtain ⟨F1, m, deF, hm, hdeF, hmd, hirr, hx, hu, hle, hker⟩ := d.irreducible_factor_height_bound hd h F hF c hpos
  have hcd := d.delc_le_del c
  have hdel : 1 ≤ d.del := by
    have : 1 ≤ m * deF := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT0 : 0 < hT F1 := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have : (m : ℝ) * hT F1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have hu' : UDegLE ((d.D + 1) * d.del) F1 := fun s hs =>
    (hu s hs).trans (Nat.mul_le_mul_left _ hcd)
  obtain ⟨Q, hQx, hQu, hQ, hS⟩ := d.up_siegel hd F1 deF hdeF
    ((Nat.le_mul_of_pos_left deF (by omega)).trans (hmd.trans hcd)) hirr hx hu' hT0
  obtain ⟨g, hg, hgc, hC⟩ := d.up_cauchy hd hdel c F1 deF hx hker Q hQx hQu hQ
  have hL := hLAM c g hg hgc
  have hN := d.up_count hd hdel
  have hn : (0 : ℝ) < d.n96 := by
    have : 0 < d.n96 := by
      unfold n96
      have : 0 < (d.N + 1) := Nat.succ_pos _
      positivity
    exact_mod_cast this
  have hDF : (0 : ℝ) < (d.D + 2) * deF := by
    have : (1 : ℝ) ≤ deF := by exact_mod_cast hdeF
    positivity
  have hlaw : d.laW ≤ max 0 d.laW := le_max_right _ _

  have key : d.n96 * hT F1 / ((d.D + 2) * deF) ≤ d.n96 * d.upB := by
    unfold upB
    nlinarith
  have key2 : hT F1 ≤ (d.D + 2) * deF * d.upB := by
    rw [div_le_iff₀ hDF] at key
    have : d.n96 * hT F1 ≤ d.n96 * ((d.D + 2) * deF * d.upB) := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have hmdR : (m : ℝ) * deF ≤ d.delc c := by exact_mod_cast hmd
  calc ReciprocityTheory.MultiplicativeHeights.h0 (F c) ≤ m * hT F1 := hle
    _ ≤ m * ((d.D + 2) * deF * d.upB) := by gcongr
    _ = (d.D + 2) * (m * deF) * d.upB := by ring
    _ ≤ (d.D + 2) * d.delc c * d.upB := by gcongr
end ReciprocityTheory.ChartRestriction.G.T0.Data
