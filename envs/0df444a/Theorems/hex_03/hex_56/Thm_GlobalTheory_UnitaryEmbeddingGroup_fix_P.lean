-- Prove2me | Theorems.hex_03.hex_56.Thm_GlobalTheory_UnitaryEmbeddingGroup_fix_P
-- name    : GlobalTheory.UnitaryEmbeddingGroup.fix_P
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:18:09.106634+00:00
-- url     : https://prove2.me/theorems/0356f80b-b7b0-5891-8dc3-49d271a181be
-- title:
--   Unitary Embedding Group: fix P
-- statement:
--   The Unitary Embedding Group construction uses the fix P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryEmbeddingStabilizer.lean#L178-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryEmbeddingStabilizer.lean#L178-L194

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingGroup
variable {D : D7}
local infixl:70 " ⋆ₘ " => HMul.hMul
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
variable (hε : ε ≠ 0)
include hε

theorem GlobalTheory.UnitaryEmbeddingGroup.fix_P (g : GA D B) (hg : mt B g ⋆ₘ d.a.map (incA D) = d.a.map (incA D)) :
    mt B g ⋆ₘ (frameMat B A d.ι).map (incA D) = (frameMat B A d.ι).map (incA D) ⋆ₘ
      ((GlobalTheory.UnitaryEmbeddingProperties.qM d).map (incA D) ⋆ₘ mt B g ⋆ₘ (frameMat B A d.ι).map (incA D)) := by sorry
