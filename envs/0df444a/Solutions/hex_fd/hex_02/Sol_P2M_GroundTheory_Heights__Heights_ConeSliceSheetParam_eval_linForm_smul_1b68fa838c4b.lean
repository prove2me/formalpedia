-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeSliceSheetParam_eval_linForm_smul_1b68fa838c4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:06:23.497227+00:00
-- url     : https://prove2.me/submissions/fe3164ec-bdb7-4671-8562-efdfa7b519a8

import Mathlib
import Definitions.hex_f4.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeSliceSheetParam
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_fd.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceDim
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_8c.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMassFinite
import Definitions.hex_c2.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeScaling
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeSliceSheetParam
import Theorems.hex_ae.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_eval_smul_of_isHomogeneous_a2658f884797
import Theorems.hex_84.hex_45.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6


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
open MvPolynomial MeasureTheory Matrix Set ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ConeSliceSheetParam
namespace GroundTheory.Heights₂.Heights.ConeSliceSheetParam
theorem _root_.solution {n : ℕ} (ℓ : Fin n → ℂ) (t : ℂ) (x : Fin n → ℂ) :
    eval (t • x) (linForm ℓ) = t * eval x (linForm ℓ) := by
  rw [eval_smul_of_isHomogeneous (SliceIdeal.isHomogeneous_linForm ℓ), pow_one]
end GroundTheory.Heights₂.Heights.ConeSliceSheetParam
