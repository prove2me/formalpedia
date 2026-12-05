-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_3_iii_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:36:19.587983+00:00
-- url     : https://prove2.me/submissions/a7e69fa9-1558-4e2b-be53-ba47cf8f6ce8

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Theorems.hex_aa.hex_1b.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_i_v3
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem expTailCandidateLaplace (d μ r β : ℝ) (hd : 0 < d) (hμ : 0 < μ) (hr : 0 < r)
    (hg : r < d * μ) (hβ : 0 < β) :
    let w := fun x : ℝ => d⁻¹ * (1 + r / (d * μ - r) *
      (1 - Real.exp (-(μ - r / d) * x)))
    IntegrableOn (fun x => Real.exp (-β * x) * w x) (Ioi 0) volume ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * w x) =
      (β * (d - r / (μ + β)))⁻¹ := by
  dsimp only
  let c : ℝ := r / (d * μ - r)
  let g : ℝ := μ - r / d
  have hgap : 0 < g := by
    dsimp [g]
    apply sub_pos.mpr
    exact (div_lt_iff₀ hd).mpr (by simpa [mul_comm] using hg)
  have hβg : 0 < β + g := add_pos hβ hgap
  let f := fun x : ℝ => (d⁻¹ * (1 + c)) * Real.exp (-β * x)
  let k := fun x : ℝ => (d⁻¹ * c) * Real.exp (-(β + g) * x)
  have hrew (x : ℝ) :
      Real.exp (-β * x) * (d⁻¹ * (1 + c * (1 - Real.exp (-g * x)))) = f x - k x := by
    dsimp [f, k]
    rw [show -(β + g) * x = (-β * x) + (-g * x) by ring, Real.exp_add]
    ring
  have hf : IntegrableOn f (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -β) (neg_lt_zero.mpr hβ) 0).const_mul _
  have hk : IntegrableOn k (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(β + g)) (neg_lt_zero.mpr hβg) 0).const_mul _
  change IntegrableOn (fun x => Real.exp (-β * x) *
      (d⁻¹ * (1 + c * (1 - Real.exp (-g * x))))) (Ioi 0) volume ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) *
       (d⁻¹ * (1 + c * (1 - Real.exp (-g * x))))) = (β * (d - r / (μ + β)))⁻¹
  simp_rw [hrew]
  refine ⟨hf.sub hk, ?_⟩
  rw [integral_sub hf hk]
  dsimp [f, k]
  rw [integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hβ), integral_exp_mul_Ioi (neg_lt_zero.mpr hβg)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hμb : 0 < μ + β := add_pos hμ hβ
  have hcg : c * g = r / d := by
    dsimp [c, g]
    calc
      r / (d * μ - r) * (μ - r / d) =
          r / (d * μ - r) * ((d * μ - r) / d) := by
        apply congrArg (fun z : ℝ => r / (d * μ - r) * z)
        field_simp [ne_of_gt hd] <;> ring
      _ = r / d := by field_simp [ne_of_gt hd, ne_of_gt (sub_pos.mpr hg)]
  have hsum : g + c * g = μ := by
    rw [hcg]
    dsimp [g]
    ring
  have hfact : d - r / (μ + β) = d * (β + g) / (μ + β) := by
    dsimp [g]
    field_simp [ne_of_gt hd, ne_of_gt hμb] <;> ring
  calc
    d⁻¹ * (1 + c) * (1 / β) - d⁻¹ * c * (1 / (β + g)) =
        (β + (g + c * g)) / (d * β * (β + g)) := by
      field_simp [ne_of_gt hd, ne_of_gt hβ, ne_of_gt hβg] <;> ring
    _ = (β * (d - r / (μ + β)))⁻¹ := by
      rw [hsum, hfact]
      field_simp [ne_of_gt hd, ne_of_gt hβ, ne_of_gt hβg, ne_of_gt hμb] <;> ring

theorem solution : exercise8_3_iii_v3 := by
  intro Ω _ P _ D ψ W hψ hW hBV hup r μ hr hμ htail
  let K := descendingJumpTail D.triplet.levyMeasure
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  have hd_mass := part_exercise8_3_i_v3 Ω P D hBV hup
  have hd : 0 < d := hd_mass.1
  have hTail (b : ℝ) (hb : 0 ≤ b) :
      (∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) * K y) = r / (μ + b) := by
    have hmb := add_pos_of_pos_of_nonneg hμ hb
    calc
      _ = ∫ y in Ioi (0 : ℝ), r * Real.exp (-(μ + b) * y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        change Real.exp (-(b * y)) * descendingJumpTail D.triplet.levyMeasure y = r * Real.exp (-(μ + b) * y)
        rw [htail y hy, show -(μ + b) * y = (-μ*y) + (-(b*y)) by ring, Real.exp_add]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hmb)]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  have hPlain : (∫ y in Ioi (0 : ℝ), K y) = r / μ := by
    simpa using hTail 0 le_rfl
  have hsub : r < d * μ := by
    have h := hd_mass.2
    change d⁻¹ * (∫ y in Ioi (0 : ℝ), K y) < 1 at h
    rw [hPlain, ← div_eq_inv_mul, div_lt_iff₀ hd, one_mul] at h
    exact (div_lt_iff₀ hμ).1 h
  have hψT (b : ℝ) (hb : 0 ≤ b) :
      ψ b = tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure b := by
    rw [(hψ b 1 hb zero_lt_one).2]
    change Real.log (∫ w, Real.exp (b * D.X 1 w) ∂P) / ((1 : NNReal) : ℝ) = _
    rw [(source_result81_law_positive_mgf Ω P D 1 b hb).2]
    simp
  have hψExp (b : ℝ) (hb : 0 < b) : ψ b = b * (d - r / (μ + b)) := by
    have h := (sourceBVNormalizedTailV1 Ω P D hBV b hb).2
    change tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure b / b =
      d - ∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) * K y at h
    rw [← hψT b hb.le, hTail b hb.le] at h
    exact ((div_eq_iff (ne_of_gt hb)).1 h).trans (mul_comm _ _)
  have hψpos (b : ℝ) (hb : 0 < b) : 0 < ψ b := by
    rw [hψExp b hb]
    apply mul_pos hb (sub_pos.mpr ((div_lt_iff₀ (add_pos hμ hb)).2 ?_))
    linarith [mul_pos hd hb]
  let w := fun x : ℝ => d⁻¹ * (1 + r / (d * μ - r) * (1 - Real.exp (-(μ - r / d) * x)))
  have hwcont : Continuous w := by
    dsimp [w]
    fun_prop
  have hgap : 0 < μ - r / d := sub_pos.mpr ((div_lt_iff₀ hd).2 (by linarith))
  have hwnonneg (x : ℝ) (hx : 0 < x) : 0 ≤ w x := by
    apply mul_nonneg (inv_nonneg.mpr hd.le)
    have h : 0 ≤ 1 - Real.exp (-(μ - r / d) * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgap.le) hx.le))
    exact add_nonneg zero_le_one (mul_nonneg (div_nonneg hr.le (sub_pos.mpr hsub).le) h)
  have hw0 := hW 0 le_rfl
  have hRoot := hw0.1.2.1
  change 0 ≤ Phi ψ 0 ∧ ψ (Phi ψ 0) = 0 at hRoot
  have hPhi : Phi ψ 0 = 0 := by
    by_contra hn
    exact (hψpos _ (lt_of_le_of_ne hRoot.1 (Ne.symm hn))).ne' hRoot.2
  have hEqPos := AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq
    (W 0) w 0 (hw0.2.2.2.1.mono Ioi_subset_Ici_self) hwcont.continuousOn
    (fun x _ => hw0.2.2.1 x) hwnonneg (by
      intro b hb
      have hWB := hw0.2.2.2.2.2 b hb.le (by rwa [hPhi])
      have hT := expTailCandidateLaplace d μ r b hd hμ hr hsub hb
      refine ⟨hWB.1, hT.1, ?_⟩
      rw [hWB.2, hT.2, sub_zero, hψExp b hb])
  have hEq0 : W 0 0 = w 0 := by
    haveI : NeBot (𝓝[>] (0 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hw0.2.2.2.1 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      hwcont.continuousAt.continuousWithinAt.tendsto
    exact Filter.mem_of_superset (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)) hEqPos
  refine ⟨sub_pos.mpr hsub, ?_⟩
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hp
  · exact hEq0
  · exact hEqPos x hp

