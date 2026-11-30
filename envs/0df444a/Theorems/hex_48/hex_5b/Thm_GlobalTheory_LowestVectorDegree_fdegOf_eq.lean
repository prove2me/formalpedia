-- Prove2me | Theorems.hex_48.hex_5b.Thm_GlobalTheory_LowestVectorDegree_fdegOf_eq
-- name    : GlobalTheory.LowestVectorDegree.fdegOf_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:27.97213+00:00
-- url     : https://prove2.me/theorems/485bcf73-e53c-5b09-812d-575e08789389
-- title:
--   Lowest Vector Degree: fdeg Of eq
-- statement:
--   The Lowest Vector Degree construction uses the fdeg Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegFdegOfOfIsDS.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegFdegOfOfIsDS.lean#L8-L28

import Mathlib
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfOfIsDS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open GlobalTheory GlobalTheory.LowestVectorDegree

theorem GlobalTheory.LowestVectorDegree.fdegOf_eq {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d : ℝ} (h : IsFdeg (Formalism.REAL.muG ε) σ d) {w : H} (hw : w ≠ 0) :
    fdegOf (Formalism.REAL.muG ε) σ w = d := by sorry
