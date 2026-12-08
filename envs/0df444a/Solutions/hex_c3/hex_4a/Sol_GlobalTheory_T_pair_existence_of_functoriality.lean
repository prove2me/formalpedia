-- Prove2me | solution 1 for GlobalTheory.T.pair_existence_of_functoriality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:35.510815+00:00
-- url     : https://prove2.me/submissions/f64d17d5-3f29-4d6f-ace0-350454af202a

import Mathlib
import Definitions.hex_61.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctoriality
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_48.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctorialityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1a.hex_c0.Thm_GlobalTheory_PairIt_pairEx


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → PairEx := by
  first | exact @GlobalTheory.PairIt.pairEx | exact GlobalTheory.PairIt.pairEx | (intros; apply GlobalTheory.PairIt.pairEx <;> assumption)
end _root_.GlobalTheory.T
