-- Prove2me | solution 1 for PositivityTheory.Tls2.Ming3.LawX.integral_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:18:17.719858+00:00
-- url     : https://prove2.me/submissions/4f01f065-99ed-4f5b-88bd-6a7222e16578

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_85.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairDetTwist
import Definitions.hex_06.hex_15.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_RealPowerProductEqOne
import Theorems.hex_86.hex_fa.Thm_PositivityTheory_Tls2_Ming3_LawX_nabs_inv
import Theorems.hex_38.hex_f7.Thm_PositivityTheory_Tls2_Ming3_LawX_inv_natPow_rpow_neg_half_even_eq_pow
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3 PositivityTheory.Tls2.Ming3.LawX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.Tls2.Ming3.LawX
theorem _root_.solution (hcov : CovSt) (ν : Measure k) (hν : IsUnitVol ν) {r N : ℕ} (μ : kˣ →* ℂˣ)
    (g : GL (Fin r) k) (h : GL (Fin N) k) (Φ : Matrix (Fin N) (Fin r) k → ℂ) :
    ∫ x, om μ g h Φ x ∂volM ν (Fin N) (Fin r) =
      (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * ((μ (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) *
        ((nabs k (Matrix.GeneralLinearGroup.det g) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        ((nabs k (Matrix.GeneralLinearGroup.det h) ^ ((r : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x, Φ x ∂volM ν (Fin N) (Fin r) := by
  simp only [om]
  rw [integral_const_mul, hcov k ν hν N r h⁻¹ g Φ, map_inv, nabs_inv, Fintype.card_fin, Fintype.card_fin]
  have hR := inv_natPow_rpow_neg_half_even_eq_pow (nabs_pos' k (Matrix.GeneralLinearGroup.det g))
    (nabs_pos' k (Matrix.GeneralLinearGroup.det h)) (N : ℝ) (r : ℝ)
  have hR' := congrArg (fun x : ℝ => (x : ℂ)) hR
  set C : ℂ := (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * ((μ (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ)
  set I := ∫ x, Φ x ∂volM ν (Fin N) (Fin r)
  simp only [Complex.ofReal_mul] at hR' ⊢
  linear_combination (C * I) * hR'
end PositivityTheory.Tls2.Ming3.LawX
