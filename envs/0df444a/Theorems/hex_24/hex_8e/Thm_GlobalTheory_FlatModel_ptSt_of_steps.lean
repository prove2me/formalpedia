-- Prove2me | Theorems.hex_24.hex_8e.Thm_GlobalTheory_FlatModel_ptSt_of_steps
-- name    : GlobalTheory.FlatModel.ptSt_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:00:13.767588+00:00
-- url     : https://prove2.me/theorems/248e1883-d4dc-564a-9929-f53fe9f2c51a
-- title:
--   Flat Model: pt St of steps
-- statement:
--   The Flat Model construction uses the pt St of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointwiseOfTateValueBound.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointwiseOfTateValueBound.lean#L20-L34

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_0d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPowerStatement
import Definitions.hex_ae.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPowerTangentStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseOfTateValueBound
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.ptSt_of_steps : GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → TateSt → ValueSt → BoundSt → PtSt := by sorry
