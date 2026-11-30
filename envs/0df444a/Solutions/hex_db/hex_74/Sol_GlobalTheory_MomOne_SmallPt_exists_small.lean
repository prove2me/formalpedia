-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.exists_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:15.773055+00:00
-- url     : https://prove2.me/submissions/5d1e8027-2f10-4c45-b471-c3b66524453d

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_24.hex_19.Thm_GlobalTheory_MomOne_SmallPt_exists_ev_eq
import Theorems.hex_7b.hex_b7.Thm_GlobalTheory_MomOne_SmallPt_ev_cub
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_MomOne_SmallPt_norm_coeff_one_cub
import Theorems.hex_09.hex_5b.Thm_GlobalTheory_MomOne_SmallPt_bd_cub
import Theorems.hex_95.hex_df.Thm_GlobalTheory_MomOne_Mdl_exists_pointHom
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution (h : M.Ok) {u : ℂ_[q]} (hu : ‖u‖ < 1) : ∃ p, M.Small p ∧ u = M.ι (M.u p) := by
  classical
  have hf := bd_cub h hu
  have hc1 := norm_coeff_one_cub h hu
  have h0 : constantCoeff (cub M.W u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, cub, coeff_mk]; simp
  have hu3 : ‖u ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by norm_num)
  obtain ⟨w, hw, hev⟩ := exists_ev_eq hf h0 hc1 hu3
  rw [ev_cub] at hev
  by_cases hw0 : w = 0
  · subst hw0
    have hu0 : u = 0 := by
      have h3 : u ^ 3 = 0 := by rw [← hev]; ring
      exact (pow_eq_zero_iff (by norm_num)).1 h3
    refine ⟨0, by unfold Mdl.Small; exact Or.inl (zero_mem _), ?_⟩
    unfold Mdl.u
    simp [hu0]
  · have hOk := h
    unfold Mdl.Ok at hOk
    obtain ⟨-, ha1, ha2, ha3, ha4, ha6, hΔ, -, -⟩ := hOk
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hrel : w = u ^ 3 + M.W.a₁ * u * w + M.W.a₂ * u ^ 2 * w + M.W.a₃ * w ^ 2 +
        M.W.a₄ * u * w ^ 2 + M.W.a₆ * w ^ 3 := by linear_combination hev
    have hwu : ‖w‖ < ‖u‖ := by
      by_contra hle
      push Not at hle
      have hw1 : ‖w‖ ≤ 1 := hw.le
      have hu1 : ‖u‖ ≤ 1 := hu.le
      have add_le : ∀ x y : ℂ_[q], ‖x‖ ≤ ‖w‖ ^ 2 → ‖y‖ ≤ ‖w‖ ^ 2 → ‖x + y‖ ≤ ‖w‖ ^ 2 :=
        fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      have t1 : ‖u ^ 3‖ ≤ ‖w‖ ^ 2 := by
        rw [norm_pow]
        calc ‖u‖ ^ 3 ≤ ‖w‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hle 3
          _ = ‖w‖ * ‖w‖ ^ 2 := by ring
          _ ≤ 1 * ‖w‖ ^ 2 := by gcongr
          _ = ‖w‖ ^ 2 := one_mul _
      have t2 : ‖M.W.a₁ * u * w‖ ≤ ‖w‖ ^ 2 := by
        rw [norm_mul, norm_mul]
        calc ‖M.W.a₁‖ * ‖u‖ * ‖w‖ ≤ 1 * ‖w‖ * ‖w‖ := by gcongr
          _ = ‖w‖ ^ 2 := by ring
      have t3 : ‖M.W.a₂ * u ^ 2 * w‖ ≤ ‖w‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow]
        calc ‖M.W.a₂‖ * ‖u‖ ^ 2 * ‖w‖ ≤ 1 * ‖w‖ ^ 2 * 1 := by gcongr
          _ = ‖w‖ ^ 2 := by ring
      have t4 : ‖M.W.a₃ * w ^ 2‖ ≤ ‖w‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        calc ‖M.W.a₃‖ * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 := by gcongr
          _ = ‖w‖ ^ 2 := one_mul _
      have t5 : ‖M.W.a₄ * u * w ^ 2‖ ≤ ‖w‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow]
        calc ‖M.W.a₄‖ * ‖u‖ * ‖w‖ ^ 2 ≤ 1 * 1 * ‖w‖ ^ 2 := by gcongr
          _ = ‖w‖ ^ 2 := by ring
      have t6 : ‖M.W.a₆ * w ^ 3‖ ≤ ‖w‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        calc ‖M.W.a₆‖ * ‖w‖ ^ 3 = ‖M.W.a₆‖ * ‖w‖ * ‖w‖ ^ 2 := by ring
          _ ≤ 1 * 1 * ‖w‖ ^ 2 := by gcongr
          _ = ‖w‖ ^ 2 := by ring
      have hb := add_le _ _ (add_le _ _ (add_le _ _ (add_le _ _ (add_le _ _ t1 t2) t3) t4) t5) t6
      rw [← hrel] at hb
      nlinarith
    have hΔ0 : M.W.Δ ≠ 0 := by
      intro e; rw [e, norm_zero] at hΔ; exact zero_ne_one hΔ
    have heq : M.W.toAffine.Equation (u / w) (-1 / w) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      field_simp
      linear_combination hev
    have hns := (M.W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ0).1 heq
    obtain ⟨φ, hsurj, hker, hφ⟩ := Mdl.exists_pointHom q M h
    obtain ⟨z, hz⟩ := hsurj (WeierstrassCurve.Affine.Point.some (u / w) (-1 / w) hns)
    have hzL : z ∉ M.L.lattice := fun hz' => by
      rw [(hker z).2 hz'] at hz; cases hz
    obtain ⟨hz1, hz2⟩ := hφ z hzL
    rw [hz2, WeierstrassCurve.Affine.Point.some.injEq] at hz
    refine ⟨z, ?_, ?_⟩
    · unfold Mdl.Small
      right
      rw [hz.1, norm_div]
      exact (one_lt_div hwpos).2 hwu
    · unfold Mdl.u
      rw [if_neg hzL, map_div₀, map_neg, hz.1, hz.2]
      field_simp
end GlobalTheory.MomOne.SmallPt
