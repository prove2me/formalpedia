-- Prove2me | Theorems.hex_12.hex_ef.Thm_InverseGalois_fundamentalGroup_punctured_plane_one
-- name    : InverseGalois.fundamentalGroup_punctured_plane_one
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T14:18:19.943438+00:00
-- url     : https://prove2.me/theorems/12ef99cd-4deb-55b2-8892-3ba7961cb4ef
-- title:
--   Fundamental group of the once-punctured plane is Z
-- statement:
--   For a in C, pi_1(C minus {a}, x) is isomorphic to Z (infinite cyclic, written multiplicatively).
-- source:
--   child lemma of InverseGalois.fundamentalGroup_punctured_plane_free

import Mathlib

theorem InverseGalois.fundamentalGroup_punctured_plane_one (a x : ℂ) (hx : x ∉ ({a} : Set ℂ)) :
    Nonempty (FundamentalGroup {z : ℂ // z ∉ ({a} : Set ℂ)} ⟨x, hx⟩ ≃* Multiplicative ℤ) := by sorry
