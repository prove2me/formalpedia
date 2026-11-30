-- Prove2me | Theorems.hex_32.hex_9d.Thm_GlobalTheory_Harm_laplacian_mul
-- name    : GlobalTheory.Harm.laplacian_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:01:58.256303+00:00
-- url     : https://prove2.me/theorems/329d873e-2a0c-53f4-9a58-583a8f1d374d
-- title:
--   Harm: laplacian mul
-- statement:
--   The Harm construction uses the laplacian mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L17-L22

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.laplacian_mul (t : T) (a : Fin p) (b : Fin q) (P Q : Poly R T p q κ) :
    laplacian t a b (P * Q) =
      laplacian t a b P * Q + P * laplacian t a b Q + cross t a b P Q + cross t a b Q P := by sorry
