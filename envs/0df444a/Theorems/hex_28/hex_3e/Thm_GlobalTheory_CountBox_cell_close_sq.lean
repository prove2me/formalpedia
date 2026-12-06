-- Prove2me | Theorems.hex_28.hex_3e.Thm_GlobalTheory_CountBox_cell_close_sq
-- name    : GlobalTheory.CountBox.cell_close_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:32:34.001864+00:00
-- url     : https://prove2.me/theorems/283e713d-c73b-5d97-9cb7-256ebdb5981e
-- title:
--   Count Box: cell close sq
-- statement:
--   The Count Box construction uses the cell close sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedNormIdealElementsFiniteCount.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedNormIdealElementsFiniteCount.lean#L86-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormIdealElementsFiniteCount
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CountBox

theorem GlobalTheory.CountBox.cell_close_sq (m : ℕ) (hm : 1 ≤ m) (T : ℝ) (hT : 0 ≤ T) (z w : ℂ) (hz : ‖z‖ ^ 2 ≤ T) (hw : ‖w‖ ^ 2 ≤ T)
    (hre : cellIdx m (Real.sqrt T) z.re = cellIdx m (Real.sqrt T) w.re)
    (him : cellIdx m (Real.sqrt T) z.im = cellIdx m (Real.sqrt T) w.im) :
    ‖z - w‖ ^ 2 ≤ 8 * T / (m : ℝ) ^ 2 := by sorry
