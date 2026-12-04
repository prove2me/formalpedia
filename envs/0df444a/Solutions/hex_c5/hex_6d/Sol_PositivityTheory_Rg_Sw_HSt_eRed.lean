-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.eRed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:27:20.989058+00:00
-- url     : https://prove2.me/submissions/7c4d86d3-16e5-4461-b2a7-6f9d421cee4d

import Definitions.hex_4e.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FdProps
import Definitions.hex_be.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetUnitOfInK
import Theorems.hex_14.hex_3c.Thm_PositivityTheory_Rg_Sw_HSt_fz_twist
import Theorems.hex_af.hex_79.Thm_PositivityTheory_Rg_Sw_HSt_rhoP_twist
import Theorems.hex_e4.hex_cc.Thm_PositivityTheory_Rg_Sw_HSt_det_nU
import Theorems.hex_dc.hex_b7.Thm_PositivityTheory_Rg_Sw_LVs_isUnit_det_of_InG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
theorem solution : ERed := by
  intro h n m e hmn Kg _ _ _ _ _ _ μ _ ι hι hK
  obtain ⟨P, ψ, a, b, x, h1, h2, h3, h4, h5⟩ := h n m hmn Kg μ ι hι hK
  have hKk : ∀ k, InK (ι k) := fun k => (hK (ι k)).2 ⟨k, rfl⟩
  have tOp_twist : ∀ (z : ℂ), tOp μ ι (rhoP ι m e P) ψ a b (fz m e z) x =
      (x.det ^ e * a.det ^ e * b.det ^ e) * tOp μ ι (rhoP ι m 0 P) ψ a b (fz m 0 z) x := by
    intro z
    unfold tOp
    rw [← integral_const_mul]
    congr 1
    funext k
    have hin : (∫ (t : Fin n → Fin n → ℝ), fz m e z (x * ι k * a * nU (herm t) * b) * ψ t)
        = (x.det ^ e * (ι k).det ^ e * a.det ^ e * b.det ^ e) *
          ∫ (t : Fin n → Fin n → ℝ), fz m 0 z (x * ι k * a * nU (herm t) * b) * ψ t := by
      rw [← integral_const_mul]
      congr 1
      funext t
      rw [fz_twist m e z, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_nU, mul_one,
        mul_zpow, mul_zpow, mul_zpow]
      ring
    rw [hin, ← rhoP_twist ι hKk m e P k]
    ring
  refine ⟨P, ψ, a, b, x, h1, h2, h3, h4, ?_⟩
  have hfun : (fun z : ℂ => tOp μ (⇑ι) (rhoP (⇑ι) m e P) ψ a b (fz m e z) x)
      = fun z : ℂ => (x.det ^ e * a.det ^ e * b.det ^ e) * tOp μ (⇑ι) (rhoP (⇑ι) m 0 P) ψ a b (fz m 0 z) x := by
    funext z
    exact tOp_twist z
  rw [hfun, deriv_const_mul_field']
  refine mul_ne_zero ?_ h5
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact zpow_ne_zero _ (isUnit_det_of_InG h4).ne_zero
  · exact zpow_ne_zero _ (isUnit_det_of_InG h2).ne_zero
  · exact zpow_ne_zero _ (isUnit_det_of_InG h3).ne_zero
