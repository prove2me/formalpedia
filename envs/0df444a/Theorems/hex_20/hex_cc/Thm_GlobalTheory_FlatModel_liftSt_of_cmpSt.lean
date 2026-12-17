-- Prove2me | Theorems.hex_20.hex_cc.Thm_GlobalTheory_FlatModel_liftSt_of_cmpSt
-- name    : GlobalTheory.FlatModel.liftSt_of_cmpSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:56:25.538109+00:00
-- url     : https://prove2.me/theorems/20cc258d-46d3-5f78-92d4-54a29d2802ad
-- title:
--   Flat Model: lift St of cmp St
-- statement:
--   The Flat Model construction uses the lift St of cmp St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftingOfComparison.lean#L33-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftingOfComparison.lean#L33-L113

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionFieldStatement
import Definitions.hex_ea.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuationStatement
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSubextensionPointStatement
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteTypeStatement
import Definitions.hex_f0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDvrExtensionStatement
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparison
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

theorem GlobalTheory.FlatModel.liftSt_of_cmpSt (hC : CmpSt) : LiftSt := by sorry
