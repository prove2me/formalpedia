-- Prove2me | Theorems.hex_41.hex_44.Thm_GlobalTheory_Core_Rk_EulerProd_bounded_of_isParamFun
-- name    : GlobalTheory.Core.Rk.EulerProd.bounded_of_isParamFun
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:54:11.371955+00:00
-- url     : https://prove2.me/theorems/414484d9-b763-5e77-88ac-43813a756cf5
-- title:
--   Euler Prod: bounded of is Param Fun
-- statement:
--   The Euler Prod construction uses the bounded of is Param Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingEulerProductFarRight.lean#L45-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingEulerProductFarRight.lean#L45-L73

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonCoefficientBoundedSphericalUnramifiedStatement
import Definitions.hex_fc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralUnramifiedPlacesUnionEqLocalFactorsStatement
import Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoSetIntegralUnramifiedOutsideOpenSubsetStatement
import Definitions.hex_9a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialNormalizingFactorProductAnalyticNeZeroStatement
import Definitions.hex_93.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasProdPartialLFunctionTwistedByCharLocalFactorsStatement
import Definitions.hex_56.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingEulerProductFarRight
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.EulerProd
open Filter Topology

theorem GlobalTheory.Core.Rk.EulerProd.bounded_of_isParamFun (hP : GlobalTheory.Published.CuspRapidDecay) {D : D7} (hB : ParamBoundOn D (fun _ => True))
    {θ : InfFam D} {A : HSp D} {cA : CptF A} {L : Lat A} (hθ : IsInfFam θ) (hL : IsSelfDualC A L)
    (m : Measure (GA D A)) (hm : m.IsHaarMeasure) {Sf : Finset (FinPl D)} {u : GA D A → ℂ} (hu : u ∈ A0 θ A cA)
    {par : GlobalTheory.LFun.Fam D.host.E} (hpar : GlobalTheory.LFun.IsParamFun D.sp.cm.sig A.gram L (Sf : Set (FinPl D)) u par) :
    GlobalTheory.LFun.Bounded (GlobalTheory.LFun.above D.host.E (Sf : Set (FinPl D))) par A.rank ((A.rank : ℝ) / 2) := by sorry
