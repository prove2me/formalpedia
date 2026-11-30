-- Prove2me | solution 1 for Auto.aux_planeRescale_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:17.242194+00:00
-- url     : https://prove2.me/submissions/d00796b5-2ebf-45e5-95a4-67e9eda8047a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (Psi : RealPlane → ℝ)
    (hpos : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * Psi v)
    {t : ℝ} (ht : 0 < t) :
    ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * aux_planeRescale t Psi v := by
  intro g hg
  let gt : ℝ → ℝ := fun x => g (t * x)
  have hgt : aux_bounded gt := by
    constructor
    · exact hg.1.comp (by fun_prop)
    · apply hg.2.subset
      rintro y ⟨x, rfl⟩
      exact ⟨t * x, rfl⟩
  let F : RealPlane → ℝ := fun q => gt q.1 * gt q.2 * Psi q
  have hbase : 0 ≤ ∫ q : RealPlane, F q := by simpa [F] using hpos gt hgt
  have hformula : (fun v : RealPlane => g v.1 * g v.2 * aux_planeRescale t Psi v) =
      fun v : RealPlane => t⁻¹ ^ 2 * F (t⁻¹ • v) := by
    funext v
    have hscalev : t⁻¹ • v = (t⁻¹ * v.1, t⁻¹ * v.2) := rfl
    rw [hscalev]
    dsimp [aux_planeRescale, F, gt]
    field_simp [ne_of_gt ht]
  rw [hformula, integral_const_mul, Measure.integral_comp_inv_smul]
  norm_num [Module.finrank_prod]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  exact hbase
end Auto
