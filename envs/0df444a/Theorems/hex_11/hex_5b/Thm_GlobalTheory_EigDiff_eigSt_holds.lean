-- Prove2me | Theorems.hex_11.hex_5b.Thm_GlobalTheory_EigDiff_eigSt_holds
-- name    : GlobalTheory.EigDiff.eigSt_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:22:31.787482+00:00
-- url     : https://prove2.me/theorems/115b39a4-65a7-5990-8c6a-bc8f55716749
-- title:
--   Eig Diff: eig St holds
-- statement:
--   The Eig Diff construction uses the eig St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueStatement.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueStatement.lean#L21-L34

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePointDualBasis
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElementStatement
import Definitions.hex_bb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLinearFunctionalCmStatement
import Definitions.hex_fa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDualStatement
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DetHT
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open Classical
noncomputable section
open GlobalTheory GlobalTheory.EigDiff

theorem GlobalTheory.EigDiff.eigSt_holds : EigSt := by sorry
