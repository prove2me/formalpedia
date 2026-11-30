-- Prove2me | Theorems.hex_45.hex_fa.Thm_Formalism_CorankShareLayerCake_FR_Pgsn2pfrla_final_real
-- name    : Formalism.CorankShareLayerCake.FR.Pgsn2pfrla.final_real
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:32:42.813512+00:00
-- url     : https://prove2.me/theorems/45fa9b0b-f058-4395-93bb-715ed66e06a2
-- title:
--   Pgsn2pfrla: final real
-- statement:
--   The Pgsn2pfrla construction uses the final real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CorankShare/CorankShareProofs/SumNormSqLeHilbertSchmidt.lean#L188-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CorankShare/CorankShareProofs/SumNormSqLeHilbertSchmidt.lean#L188-L249

import Mathlib
import Definitions.hex_91.hex_87.Def_Formalism_CorankShare_StatementFR
import Definitions.hex_f9.hex_6a.Def_Formalism_CorankShare_CorankShareProofs_SumNormSqLeHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.CorankShareLayerCake Formalism.CorankShareLayerCake.FR
open Formalism.CorankShareLayerCake.FR.Pgsn2pfrla
open Finset Module LinearMap
open scoped InnerProductSpace

theorem Formalism.CorankShareLayerCake.FR.Pgsn2pfrla.final_real (D R w e ε η t X tW : ℝ) (hD : 0 < D) (hR : 0 < R) (he0 : 0 ≤ e) (he : e ≤ 1/4)
    (hε : 0 ≤ ε) (hw0 : 0 ≤ w) (hwD : w ≤ D) (ht : R * (1 - √e) ≤ t) (hX0 : 0 ≤ X)
    (hX : X ≤ η * t ^ 2 / D) (hlow : t / D * w - √w * √X ≤ tW)
    (hup : tW ≤ ε * R + R * √(ε * e)) : w ≤ (2 * η + 4 * ε + 4 * √e) * D := by sorry
