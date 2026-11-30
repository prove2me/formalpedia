-- Prove2me | Theorems.hex_28.hex_f6.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_map_aeval_incl
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.map_aeval_incl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:24.215634+00:00
-- url     : https://prove2.me/theorems/28f6c9c7-d29b-41fd-a873-7d682bc034ae
-- title:
--   Cyclic Cocycle: map aeval incl
-- statement:
--   The Cyclic Cocycle construction uses the map aeval incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L114-L127

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CyclicCocycle.map_aeval_incl (σ : E ≃ₐ[k] E) (γ : GL (Fin n) k) (p : E[X]) :
    (aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p).map σ =
      aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
        (p.map (σ.toAlgHom.toRingHom)) := by sorry
