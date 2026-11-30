-- Prove2me | Theorems.hex_18.hex_ab.Thm_GlobalTheory_CompanionTheory_UnramDual_exists_isUnit_sum
-- name    : GlobalTheory.CompanionTheory.UnramDual.exists_isUnit_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:14.415947+00:00
-- url     : https://prove2.me/theorems/18ab4ff7-4984-47aa-af69-00a2e511ac79
-- title:
--   Unram Dual: exists is Unit sum
-- statement:
--   The Unram Dual construction uses the exists is Unit sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L36-L44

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
variable {A : Type*} [CommRing A] [IsLocalRing A] {ι : Type*} [Fintype ι]

theorem GlobalTheory.CompanionTheory.UnramDual.exists_isUnit_sum [Nonempty ι] (e : ι → A ≃+* A)
    (hd : ∀ i j, i ≠ j → ∃ x, IsUnit (e i x - e j x)) : ∃ x, IsUnit (∑ i, e i x) := by sorry
