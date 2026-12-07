-- Prove2me | Theorems.hex_1a.hex_c0.Thm_GlobalTheory_PairIt_pairEx
-- name    : GlobalTheory.PairIt.pairEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:19:06.990413+00:00
-- url     : https://prove2.me/theorems/1ac05e19-8dc3-5749-9fa7-06fcd4c23067
-- title:
--   Pair It: pair Ex
-- statement:
--   The Pair It construction uses the pair Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairExistenceOfFunctoriality.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairExistenceOfFunctoriality.lean#L42-L55

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_16.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerLargerSourceMirrorCase
import Definitions.hex_df.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPairStatement
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlacesStatement
import Definitions.hex_d6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersAtRealPlacesStatement
import Definitions.hex_7e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuumIsometryOfSkeletonDatumStatement
import Definitions.hex_af.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsEqCoverDiscreteSeriesStatement
import Definitions.hex_61.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PairIt
open GlobalTheory.Chain GlobalTheory.Chain.RealIt

theorem GlobalTheory.PairIt.pairEx : GlobalTheory.FunPr.Hypotheses₂ → PairEx := by sorry
