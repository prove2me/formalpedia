-- Prove2me | Theorems.hex_2c.hex_21.Thm_GlobalTheory_CompanionTheory_PureTwist_eventually_adele
-- name    : GlobalTheory.CompanionTheory.PureTwist.eventually_adele
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:46:42.611061+00:00
-- url     : https://prove2.me/theorems/2c219133-2dbc-5f31-9ee3-9f36cb547601
-- title:
--   Pure Twist: eventually adele
-- statement:
--   The Pure Twist construction uses the eventually adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMulClosed.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMulClosed.lean#L58-L61

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_8e.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMulClosed
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTwist
open IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}

theorem GlobalTheory.CompanionTheory.PureTwist.eventually_adele (t : HeckeCharacterZeroLocus.SiegelWeilU.Af F) :
    ∀ᶠ v : HeightOneSpectrum (NumberField.RingOfIntegers F) in Filter.cofinite,
      HeckeCharacterZeroLocus.SiegelWeilU.evalV F v t ∈ v.adicCompletionIntegers F := by sorry
