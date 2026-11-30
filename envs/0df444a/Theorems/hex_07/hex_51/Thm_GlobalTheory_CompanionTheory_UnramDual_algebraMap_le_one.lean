-- Prove2me | Theorems.hex_07.hex_51.Thm_GlobalTheory_CompanionTheory_UnramDual_algebraMap_le_one
-- name    : GlobalTheory.CompanionTheory.UnramDual.algebraMap_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:36.328906+00:00
-- url     : https://prove2.me/theorems/07513d4a-4492-47b1-9a31-882845738b5d
-- title:
--   Unram Dual: algebra Map le one
-- statement:
--   The Unram Dual construction uses the algebra Map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L86-L93

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]
variable (E)

theorem GlobalTheory.CompanionTheory.UnramDual.algebraMap_le_one {a : k} (ha : valuation k a ≤ 1) :
    valuation E (algebraMap k E a) ≤ 1 := by sorry
