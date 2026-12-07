-- Prove2me | Theorems.hex_44.hex_7b.Thm_GlobalTheory_ChainNS_chainNS_holds
-- name    : GlobalTheory.ChainNS.chainNS_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:32:41.690232+00:00
-- url     : https://prove2.me/theorems/447bd513-973c-5f35-857f-2a171eb9d6e4
-- title:
--   Chain NS: chain NS holds
-- statement:
--   The Chain NS construction uses the chain NS holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainEachStepSplitPlaceWithoutExcludedParams.lean#L16-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainEachStepSplitPlaceWithoutExcludedParams.lean#L16-L59

import Mathlib
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainHeckeParameterTwistNextTargetChar
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPrimeAvoiding
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimePlacesSplit
import Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallEntriesAndStringsAvoidExcludedNormPowersStatement
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharQuotientNeOneCompletelySplitPrimeStatement
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainNS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainNS

theorem GlobalTheory.ChainNS.chainNS_holds : ∀ D : D7, ChainNS D := by sorry
