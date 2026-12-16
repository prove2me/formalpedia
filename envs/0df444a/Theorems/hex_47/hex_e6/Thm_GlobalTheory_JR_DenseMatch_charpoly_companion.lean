-- Prove2me | Theorems.hex_47.hex_e6.Thm_GlobalTheory_JR_DenseMatch_charpoly_companion
-- name    : GlobalTheory.JR.DenseMatch.charpoly_companion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:54.034696+00:00
-- url     : https://prove2.me/theorems/47e6d0de-244a-581e-89ee-0c3ff09444b0
-- title:
--   Dense Match: charpoly companion
-- statement:
--   The Dense Match construction uses the charpoly companion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L10-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L10-L64

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_42.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyConStatement
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchOfDenseSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.DenseMatch

theorem GlobalTheory.JR.DenseMatch.charpoly_companion {k : Type} [CommRing k] :
    ∀ (r : ℕ) (p : Fin r → k), (companion p).charpoly = X ^ r + ∑ i : Fin r, C (p i) * X ^ (i : ℕ) := by sorry
