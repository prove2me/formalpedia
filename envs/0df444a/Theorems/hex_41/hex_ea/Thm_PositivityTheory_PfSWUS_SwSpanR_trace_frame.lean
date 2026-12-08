-- Prove2me | Theorems.hex_41.hex_ea.Thm_PositivityTheory_PfSWUS_SwSpanR_trace_frame
-- name    : PositivityTheory.PfSWUS.SwSpanR.trace_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:48:19.447716+00:00
-- url     : https://prove2.me/theorems/41ea6c3f-8e76-5ebf-98ac-a63bf99e7b3a
-- title:
--   Sw Span R: trace frame
-- statement:
--   The Sw Span R construction uses the trace frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/MatrixInfinitySpan/RealMatch.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/MatrixInfinitySpan/RealMatch.lean#L34-L41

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

theorem PositivityTheory.PfSWUS.SwSpanR.trace_frame {m k : ℕ} (fr fri G : Matrix (Fin m) (Fin m) ℂ) (Z : Matrix (Fin m) (Fin k) ℂ)
    (h1 : fr * fri = 1) (h2 : frᴴ * G * fr = 1) :
    Matrix.trace (Zᴴ * G * Z) = Matrix.trace ((fri * Z)ᴴ * (fri * Z)) := by sorry
