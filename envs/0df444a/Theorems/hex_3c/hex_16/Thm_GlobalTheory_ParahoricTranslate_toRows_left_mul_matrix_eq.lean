-- Prove2me | Theorems.hex_3c.hex_16.Thm_GlobalTheory_ParahoricTranslate_toRows_left_mul_matrix_eq
-- name    : GlobalTheory.ParahoricTranslate.toRows_left_mul_matrix_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:00:30.172267+00:00
-- url     : https://prove2.me/theorems/3c162e6d-a87d-548a-a5d7-eb4d3fcaca84
-- title:
--   Parahoric Translate: to Rows left mul matrix eq
-- statement:
--   The Parahoric Translate construction uses the to Rows left mul matrix eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameTranslateLatticeCosetSubset.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameTranslateLatticeCosetSubset.lean#L22-L25

import Mathlib
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.ParahoricTranslate

theorem GlobalTheory.ParahoricTranslate.toRows_left_mul_matrix_eq {K : Type} [CommRing K] {r t : ℕ}
    (x : Matrix (Fin r ⊕ Fin t) (Fin r) K) (g : Matrix (Fin r) (Fin r) K) :
    Matrix.toRows₁ (x * g) = Matrix.toRows₁ x * g := by sorry
