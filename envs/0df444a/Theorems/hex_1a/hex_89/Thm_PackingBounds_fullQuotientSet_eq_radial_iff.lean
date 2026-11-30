-- Prove2me | Theorems.hex_1a.hex_89.Thm_PackingBounds_fullQuotientSet_eq_radial_iff
-- name    : PackingBounds.fullQuotientSet_eq_radial_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:04.614989+00:00
-- url     : https://prove2.me/theorems/1a89fc09-6a0a-4dd7-8eb8-d185be8e2cca
-- title:
--   PackingBounds.fullQuotientSet_eq_radial_iff
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Topology
open PackingBounds

theorem PackingBounds.fullQuotientSet_eq_radial_iff (d : ℕ) :
    fullQuotientSet d = CohnElkies.quotientSet d ↔
      ∀ f : FullAdmissible d,
        ∃ g : CohnElkies.Admissible d,
          CohnElkies.quotient g = fullQuotient f := by sorry
