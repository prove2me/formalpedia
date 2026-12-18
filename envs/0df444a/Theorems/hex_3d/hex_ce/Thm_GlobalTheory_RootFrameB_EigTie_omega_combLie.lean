-- Prove2me | Theorems.hex_3d.hex_ce.Thm_GlobalTheory_RootFrameB_EigTie_omega_combLie
-- name    : GlobalTheory.RootFrameB.EigTie.omega_combLie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:56:25.345491+00:00
-- url     : https://prove2.me/theorems/3dce6870-090d-51db-a5ff-082010fe1de3
-- title:
--   Eig Tie: omega comb Lie
-- statement:
--   The Eig Tie construction uses the omega comb Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTanAtGOfComb.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTanAtGOfComb.lean#L28-L32

import Mathlib
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairData
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointPairingCompatible
import Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatement
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_f5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PushChart
import Definitions.hex_4e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCmOrderActionMatrixOnAffineOpen
import Definitions.hex_49.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTanAtGOfComb
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_12.hex_c7.Thm_GlobalTheory_LocM_FJ_DVF_isAdicComplete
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm GlobalTheory.HtGen GlobalTheory.RootFrameB
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] GlobalTheory.CompHt.algPadicInt GlobalTheory.CompHt.algPadicField GlobalTheory.CompHt.towerPadic GlobalTheory.CompHt.factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open scoped Classical
open GlobalTheory GlobalTheory.RootFrameB GlobalTheory.RootFrameB.EigTie
open GlobalTheory.FlatModel GlobalTheory.FlatModel.RetractionModules GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.CompHt

theorem GlobalTheory.RootFrameB.EigTie.omega_combLie {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] (f : omega G) :
    ∀ (m : ℕ) (cf : Fin m → O) (xs : Fin m → LieG G), f.1 (combLie G m cf xs) = ∑ i, cf i * f.1 (xs i)
  := by sorry
