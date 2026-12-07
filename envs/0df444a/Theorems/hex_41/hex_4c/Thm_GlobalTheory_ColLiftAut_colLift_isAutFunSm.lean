-- Prove2me | Theorems.hex_41.hex_4c.Thm_GlobalTheory_ColLiftAut_colLift_isAutFunSm
-- name    : GlobalTheory.ColLiftAut.colLift_isAutFunSm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:30.856136+00:00
-- url     : https://prove2.me/theorems/414c0cb8-71dc-5203-bb4a-fbe8e71e8828
-- title:
--   Col Lift Aut: col Lift is Aut Fun Sm
-- statement:
--   The Col Lift Aut construction uses the col Lift is Aut Fun Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VerticalThetaLevelSecond.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VerticalThetaLevelSecond.lean#L86-L97

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_01.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousDefiniteThetaIntegralVectorForm
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_be.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionOpenStabilizerStatement
import Definitions.hex_6f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralConvergentDefiniteStatement
import Definitions.hex_1d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralMeasurableDefiniteStatement
import Definitions.hex_a3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralUnfoldingDefiniteStatement
import Definitions.hex_6d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VerticalThetaLevelSecond
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ColLiftAut

theorem GlobalTheory.ColLiftAut.colLift_isAutFunSm : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → GlobalTheory.FunPr.Hypotheses₂ → ∀ (D : D7), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (G₀ : Type) [Group G₀] [Fintype G₀] (Pl0 T : Type) (A : FamIn D.what₂.LL G₀ Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (G : GlobalTheory.Grid.GridPre R), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.RowBase R → G.Is → ∀ t j, j < D.R.m → ∀ Φ, IsThetaFunO R.ψ (G.Xp j).V (G.Xp (j + 1)).V Φ → ∀ φ, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.IsCuspOfType R.θ (G.Xp j) φ → (∀ h, IntegrableOn (fun g => thetaKO (G.col t j).ω g h Φ * φ g) (G.measX j).fd (G.measX j).ν) → IsAutFunSm R.θ (G.Xp (j + 1)).V (fun h => ∫ g in (G.measX j).fd, thetaKO (G.col t j).ω g h Φ * φ g ∂(G.measX j).ν) := by sorry
