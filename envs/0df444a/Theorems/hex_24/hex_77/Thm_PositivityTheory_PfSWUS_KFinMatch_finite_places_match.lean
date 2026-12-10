-- Prove2me | Theorems.hex_24.hex_77.Thm_PositivityTheory_PfSWUS_KFinMatch_finite_places_match
-- name    : PositivityTheory.PfSWUS.KFinMatch.finite_places_match
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:24:48.830355+00:00
-- url     : https://prove2.me/theorems/24777303-e1d2-5ff3-802d-3ffd248298a5
-- title:
--   KFin Match: finite places match
-- statement:
--   The KFin Match construction uses the finite places match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FiniteMatchingK2/FinitePlacesMatch.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FiniteMatchingK2/FinitePlacesMatch.lean#L20-L28

import Definitions.hex_98.hex_d3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_FinMatchGen
import Definitions.hex_fa.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FiniteMatchingK2_FinitePlacesMatch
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
open NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.KFinMatch
set_option maxHeartbeats 2000000

theorem PositivityTheory.PfSWUS.KFinMatch.finite_places_match : PositivityTheory.PfSWUS.SwMatch.FinMatch := by sorry
