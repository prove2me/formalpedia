-- Prove2me | Theorems.hex_0c.hex_00.Thm_GlobalTheory_CompanionTheory_KUFactsU_iwU_le_KU
-- name    : GlobalTheory.CompanionTheory.KUFactsU.iwU_le_KU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:15:44.91014+00:00
-- url     : https://prove2.me/theorems/0c00361e-0580-5489-9bd4-bbd46b991569
-- title:
--   KUFacts U: iw U le KU
-- statement:
--   The KUFacts U construction uses the iw U le KU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsStrictDom.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsStrictDom.lean#L35-L42

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUFactsU
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.KUFactsU.iwU_le_KU (σ : L →+* L) (n : ℕ) : IwU σ n ≤ KU σ n := by sorry
