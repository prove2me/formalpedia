-- Prove2me | solution 2 for GlobalTheory.T.cuspidalOperators_vanishingRadicalIntegrals_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:28:11.373856+00:00
-- url     : https://prove2.me/submissions/aec945a5-d5b5-4937-9131-6fee00da550c

import Mathlib
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitary
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_02.hex_50.Thm_GlobalTheory_CuspidalOpAssembly_cuspidalOperators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CuspTraceClass → ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], CuspidalOperators V μ := by
  first | exact @GlobalTheory.CuspidalOpAssembly.cuspidalOperators | exact GlobalTheory.CuspidalOpAssembly.cuspidalOperators | (intros; apply GlobalTheory.CuspidalOpAssembly.cuspidalOperators <;> assumption)
end _root_.GlobalTheory.T
