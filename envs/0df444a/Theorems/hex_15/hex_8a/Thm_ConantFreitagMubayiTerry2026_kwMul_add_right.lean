-- Prove2me | Theorems.hex_15.hex_8a.Thm_ConantFreitagMubayiTerry2026_kwMul_add_right
-- name    : ConantFreitagMubayiTerry2026.kwMul_add_right
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:34.013739+00:00
-- url     : https://prove2.me/theorems/158af96b-c6a9-5d1d-83a0-4d483382812d
-- title:
--   The Kantor-Williams multiplication is right additive in characteristic 2
-- statement:
--   In characteristic 2, x * (y + y') = x * y + x * y' for the Kantor-Williams multiplication, using (y + y')^2 = y^2 + y'^2.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2.4, proof of Lemma lem:KW

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem kwMul_add_right {F : Type} [Field F] [CharP F 2] {t : ℕ} (K : Fin t → Subfield F)
    (ω : Fin t → F) (x y y' : F) : kwMul K ω x (y + y') = kwMul K ω x y + kwMul K ω x y' := by sorry

end ConantFreitagMubayiTerry2026
