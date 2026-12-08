-- Prove2me | Theorems.hex_38.hex_bc.Thm_PositivityTheory_Rg_Sw_Glob_LamSingH_toGR_mR
-- name    : PositivityTheory.Rg.Sw.Glob.LamSingH.toGR_mR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:41:57.069542+00:00
-- url     : https://prove2.me/theorems/38bcd0e8-9802-5b72-8780-8521550beeaf
-- title:
--   Lam Sing H: to GR m R
-- statement:
--   The Lam Sing H construction uses the to GR m R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LamSing.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LamSing.lean#L65-L66

import Definitions.hex_08.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HermCocompact
import Definitions.hex_8b.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLattice
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LamSing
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.LamSingH

theorem PositivityTheory.Rg.Sw.Glob.LamSingH.toGR_mR (y : GR n) : toGR (mR y) y.2 = y := by sorry
