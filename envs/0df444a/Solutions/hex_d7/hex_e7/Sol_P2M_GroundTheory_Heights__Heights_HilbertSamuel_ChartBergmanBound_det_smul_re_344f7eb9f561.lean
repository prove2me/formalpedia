-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_det_smul_re_344f7eb9f561
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:15:57.798101+00:00
-- url     : https://prove2.me/submissions/66340ad5-5645-45bf-8c5e-850f9da8bf3c

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_9a.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexTaylor
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Asymptotics ReciprocityTheory.AnForm Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound
theorem _root_.solution {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} {lam : Fin D → ℝ}
    (hdet : H.det = ∏ j, (lam j : ℂ)) :
    ((((1 / Real.pi : ℝ) : ℂ) • H).det).re = ∏ j, lam j / Real.pi := by
  have : (((1 / Real.pi : ℝ) : ℂ) • H).det = ((∏ j, lam j / Real.pi : ℝ) : ℂ) := by
    rw [det_smul, hdet, Fintype.card_fin]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [this, Complex.ofReal_re]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound
