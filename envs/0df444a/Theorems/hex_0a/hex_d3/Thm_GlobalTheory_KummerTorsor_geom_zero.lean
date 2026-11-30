-- Prove2me | Theorems.hex_0a.hex_d3.Thm_GlobalTheory_KummerTorsor_geom_zero
-- name    : GlobalTheory.KummerTorsor.geom_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:15:20.824799+00:00
-- url     : https://prove2.me/theorems/0ad3b94e-b802-4cde-98b0-3338153107a9
-- title:
--   Kummer Torsor: geom zero
-- statement:
--   The Kummer Torsor construction uses the geom zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L119-L124

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)

theorem GlobalTheory.KummerTorsor.geom_zero (z : B) (hz : z ^ (n + 1) = 1) (hu : IsUnit (1 - z)) :
    ∑ i ∈ Finset.range (n + 1), z ^ i = 0 := by sorry
