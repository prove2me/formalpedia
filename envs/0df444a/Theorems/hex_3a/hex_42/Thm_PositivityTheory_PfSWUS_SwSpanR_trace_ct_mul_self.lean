-- Prove2me | Theorems.hex_3a.hex_42.Thm_PositivityTheory_PfSWUS_SwSpanR_trace_ct_mul_self
-- name    : PositivityTheory.PfSWUS.SwSpanR.trace_ct_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:49:29.32548+00:00
-- url     : https://prove2.me/theorems/3a42a68f-3018-573d-aa81-4ca54a0baf8c
-- title:
--   Sw Span R: trace ct mul self
-- statement:
--   The Sw Span R construction uses the trace ct mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/MatrixInfinitySpan/RealMatch.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/MatrixInfinitySpan/RealMatch.lean#L27-L32

import Definitions.hex_04.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_PsiPlaces
import Definitions.hex_8c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussMulUnitary
import Definitions.hex_48.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ExistsUnitaryDiag
import Definitions.hex_34.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_MatrixInfinitySpan_RealMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwSpanR
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS.SwMatch GlobalTheory.CompanionTheory.SiegelND

theorem PositivityTheory.PfSWUS.SwSpanR.trace_ct_mul_self {m k : ℕ} (Y : Matrix (Fin m) (Fin k) ℂ) :
    Matrix.trace (Yᴴ * Y) = ((∑ a, ∑ i, ‖Y a i‖ ^ 2 : ℝ) : ℂ) := by sorry
