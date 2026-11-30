-- Prove2me | Theorems.hex_19.hex_a8.Thm_GlobalTheory_CompanionTheory_Coproduct_bijective_one
-- name    : GlobalTheory.CompanionTheory.Coproduct.bijective_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:31.689929+00:00
-- url     : https://prove2.me/theorems/19a81a4f-5d24-5524-b872-a50a97214c4f
-- title:
--   Coproduct: bijective one
-- statement:
--   The Coproduct construction uses the bijective one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveAlgebraMapZero.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveAlgebraMapZero.lean#L21-L38

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveAlgebraMapZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Coproduct

theorem GlobalTheory.CompanionTheory.Coproduct.bijective_one {A B K : Type} [CommRing A] [CommRing B] [CommRing K]
    [Algebra A B] [Algebra A K] {ι : Fin 1 → (B →ₐ[A] K)} (h : IsWP ι) :
    Function.Bijective (ι 0) := by sorry
