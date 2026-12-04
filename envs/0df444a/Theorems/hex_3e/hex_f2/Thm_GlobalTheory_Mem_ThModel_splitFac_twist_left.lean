-- Prove2me | Theorems.hex_3e.hex_f2.Thm_GlobalTheory_Mem_ThModel_splitFac_twist_left
-- name    : GlobalTheory.Mem.ThModel.splitFac_twist_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:56:56.777233+00:00
-- url     : https://prove2.me/theorems/3ef24377-f976-5a3c-88c9-8cba6791fc3e
-- title:
--   Th Model: split Fac twist left
-- statement:
--   The Th Model construction uses the split Fac twist left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SplitFacTwistRight.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SplitFacTwistRight.lean#L64-L70

import Mathlib
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Definitions.hex_60.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonal
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalProperties
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_68.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitFacTwistRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ThModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Mem.ThModel.splitFac_twist_left {V W : HSp D} (h : V.rank ≠ W.rank) (χ χ' ν : IdC D) (x y : (AE D)ˣ) :
    splitFac V W (χ * ν) χ' x y = (if V.rank < W.rank then ν y else (ν y)⁻¹) * splitFac V W χ χ' x y := by sorry
