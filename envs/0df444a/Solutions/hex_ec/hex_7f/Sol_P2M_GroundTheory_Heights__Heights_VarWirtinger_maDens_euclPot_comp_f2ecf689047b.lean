-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VarWirtinger_maDens_euclPot_comp_f2ecf689047b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:09.07928+00:00
-- url     : https://prove2.me/submissions/c2cf6725-8513-4437-b67b-0ac6220a1dc6

import Mathlib
import Definitions.hex_f0.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarWirtinger
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_09.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetComass
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_24.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetImageAreaSet
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_70.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarWirtinger
import Theorems.hex_b2.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_SheetComassAlt_sheetJac_eq_norm_det_bfc522397957
import Theorems.hex_e0.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_TubeFormComparison_hessC_euclPot_8b94f23095e1
import Theorems.hex_72.hex_49.Thm_P2M_GroundTheory_Heights__Heights_contDiff_euclPot_53e03a97724f
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ENNReal ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.VarWirtinger
namespace GroundTheory.Heights₂.Heights.VarWirtinger
theorem _root_.solution {n D : ℕ} (s : (Fin D → ℂ) → Fin n → ℂ) (y : Fin D → ℂ)
    (hs : AnalyticAt ℂ s y) :
    maDens (fun _ : Fin D => (euclPot : (Fin n → ℂ) → ℝ) ∘ s) y =
      (D.factorial : ℝ) * (2 / Real.pi) ^ D * sheetJac s y := by
  have hφ : ContDiffAt ℝ 2 (euclPot : (Fin n → ℂ) → ℝ) (s y) :=
    (contDiff_euclPot n).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  set M := ReciprocityTheory.AnForm.A.jacC s y with hM
  have hH : hessC ((euclPot : (Fin n → ℂ) → ℝ) ∘ s) y = Mᵀ * M.map (starRingEnd ℂ) := by
    rw [ReciprocityTheory.AnForm.A.hessC_comp _ s y hs hφ, TubeFormComparison.hessC_euclPot, Matrix.mul_one]
  have hdet : (Mᵀ * M.map (starRingEnd ℂ)).det = starRingEnd ℂ (Mᴴ * M).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hnn : 0 ≤ (Mᴴ * M).det := (Matrix.posSemidef_conjTranspose_mul_self M).det_nonneg
  have hre : (starRingEnd ℂ (Mᴴ * M).det).re = ‖(Mᴴ * M).det‖ := by
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 hnn
    have e : (Mᴴ * M).det = (((Mᴴ * M).det.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h2])
    rw [e, Complex.conj_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg h1]
  rw [SheetComassAlt.sheetJac_eq_norm_det s y hs.differentiableAt, ← hre, ← hdet, ← hH]
  unfold maDens
  rw [ReciprocityTheory.AnForm.A.mdisc_const]
end GroundTheory.Heights₂.Heights.VarWirtinger
