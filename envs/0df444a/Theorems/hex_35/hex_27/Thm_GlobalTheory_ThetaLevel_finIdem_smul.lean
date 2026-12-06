-- Prove2me | Theorems.hex_35.hex_27.Thm_GlobalTheory_ThetaLevel_finIdem_smul
-- name    : GlobalTheory.ThetaLevel.finIdem_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:56:35.091755+00:00
-- url     : https://prove2.me/theorems/3527822e-94e1-5dcd-8af6-38c9c48555b0
-- title:
--   Theta Level: fin Idem smul
-- statement:
--   The Theta Level construction uses the fin Idem smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformFixedBySmallFiniteHeisenberg.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformFixedBySmallFiniteHeisenberg.lean#L106-L111

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_cd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCompactSupportInvariantOpenAddSubStatement
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupAddCharDotProductTrivialOnCompactStatement
import Definitions.hex_4d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformFixedBySmallFiniteHeisenberg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaLevel
open Matrix

theorem GlobalTheory.ThetaLevel.finIdem_smul (D : D7) (z : AE D) (hz : infPart D z = 0) : pairA D.host.F 0 1 • z = z := by sorry
