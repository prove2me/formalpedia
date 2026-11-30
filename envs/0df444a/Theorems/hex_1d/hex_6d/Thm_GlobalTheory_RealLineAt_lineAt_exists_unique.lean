-- Prove2me | Theorems.hex_1d.hex_6d.Thm_GlobalTheory_RealLineAt_lineAt_exists_unique
-- name    : GlobalTheory.RealLineAt.lineAt_exists_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:42:53.618543+00:00
-- url     : https://prove2.me/theorems/1d6dcb72-5a1d-46de-be8e-99f1e42c4f27
-- title:
--   Real Line At: line At exists unique
-- statement:
--   The Real Line At construction uses the line At exists unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsInverseChart.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsInverseChart.lean#L78-L79

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealLineAt

theorem GlobalTheory.RealLineAt.lineAt_exists_unique : ∀ D : D7, LineAtExists D ∧ LineAtUnique D := by sorry
