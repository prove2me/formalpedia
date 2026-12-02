-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_rounded_integral_linear_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:45.427153+00:00
-- url     : https://prove2.me/submissions/8955e40a-fda6-467e-a2d0-52b49b3d1760

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_96.hex_66.Thm_UnitaryProducts_PaperProof_burgarth_rounded_integral_error
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → 𝕄} {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D) :
    Tendsto (fun T : ℕ ↦
      (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) / T)
      atTop (𝓝 (∫ s in (0 : ℝ)..1, ‖H s‖)) := by
  let I := ∫ s in (0 : ℝ)..1, ‖H s‖
  let f := fun T : ℕ ↦ (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) / T
  have hb : ∀ᶠ T : ℕ in atTop, |f T - I| ≤ (D / 2) / T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have ht : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
    have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
    have he : f T - I = ((∫ t in (0 : ℝ)..T,
        ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) - (T : ℝ) * I) / T := by
      dsimp only [f]
      rw [sub_div, mul_div_cancel_left₀ I hTr.ne']
    rw [he, abs_div, abs_of_pos hTr]
    exact div_le_div_of_nonneg_right (burgarth_rounded_integral_error hd hD ht) hTr.le
  have hdiff : Tendsto (fun T ↦ f T - I) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) hb
        (tendsto_const_div_atTop_nhds_zero_nat (D / 2)))
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const I
end UnitaryProducts.PaperProof
