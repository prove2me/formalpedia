-- Prove2me | Theorems.hex_3a.hex_c7.Thm_WeilConjectures_Etale_henselianRing_radical
-- name    : WeilConjectures.Etale.henselianRing_radical
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:11.120634+00:00
-- url     : https://prove2.me/theorems/3ac78b8d-be5b-56cd-9526-2a2057f7b4a3
-- title:
--   A pair henselian along I is henselian along its radical
-- statement:
--   If $(R,I)$ is a henselian pair, then $(R,\sqrt I)$ is a henselian pair.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Section 11 (Henselian pairs), p. 28–30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.henselianRing_radical {R : Type} [CommRing R] (I : Ideal R)
    [hI : HenselianRing R I] : HenselianRing R I.radical := by sorry
