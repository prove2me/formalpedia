-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_hessC_halfLogPot_eq_349dfe29f82d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:17:50.985198+00:00
-- url     : https://prove2.me/submissions/4f05fd97-53b8-48f0-a3d3-3492932bfe5a

import Mathlib
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Theorems.hex_99.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (N : ℕ) (z : Fin N → ℂ) :
    hessC (fun y : Fin N → ℂ => (1 / 2) * Real.log (1 + ∑ i, ‖y i‖ ^ 2)) z =
      (Real.pi : ℂ) • chernCoeff 0 z := by
  have h : (fun y : Fin N → ℂ => (1 / 2) * Real.log (1 + ∑ i, ‖y i‖ ^ 2)) =
      fun y => (1 / 2 : ℝ) * HilbertSamuel.ProjFS.logPot y := rfl
  rw [h, ReciprocityTheory.AnForm.M.hessC_const_mul', HilbertSamuel.ProjFS.hessC_logPot_eq_chernCoeff 0,
    smul_smul]
  congr 1
  push_cast
  ring
end GroundTheory.Heights₂.Heights.FourB
