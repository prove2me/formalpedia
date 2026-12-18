-- Prove2me | Theorems.hex_36.hex_d4.Thm_GlobalTheory_TwV_det_unitary_adelic_point_gram_step_norm_one
-- name    : GlobalTheory.TwV.det_unitary_adelic_point_gram_step_norm_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:13.850921+00:00
-- url     : https://prove2.me/theorems/36d4ca2f-64d5-5fdc-9045-ad4410790c0b
-- title:
--   Tw V: det unitary adelic point gram step norm one
-- statement:
--   The Tw V construction uses the det unitary adelic point gram step norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetUnitaryAdelicPointGramStepNormOne.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetUnitaryAdelicPointGramStepNormOne.lean#L20-L22

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.det_unitary_adelic_point_gram_step_norm_one : ∀ (D : D7) (i : ℕ) (hi : i ≤ D.R.m) (x : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)), Matrix.GeneralLinearGroup.det x.1 ∈ Formalism.L2.DIV.U1 (sigD D) := by sorry
