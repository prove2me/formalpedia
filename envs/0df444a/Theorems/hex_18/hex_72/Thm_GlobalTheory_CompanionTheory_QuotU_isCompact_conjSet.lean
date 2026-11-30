-- Prove2me | Theorems.hex_18.hex_72.Thm_GlobalTheory_CompanionTheory_QuotU_isCompact_conjSet
-- name    : GlobalTheory.CompanionTheory.QuotU.isCompact_conjSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:57:56.101246+00:00
-- url     : https://prove2.me/theorems/1872cb39-0354-54f0-8ee0-82b5b1b043b0
-- title:
--   Quot U: is Compact conj Set
-- statement:
--   The Quot U construction uses the is Compact conj Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupport.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupport.lean#L31-L47

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
import Definitions.hex_e5.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotU
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.QuotU.isCompact_conjSet {H U : Subgroup G} (hUc : IsCompact (U : Set G))
    (hH : IsClosed (H : Set G)) (r : G) : IsCompact (conjSet H U r) := by sorry
