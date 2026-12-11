-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.kwMul_add_left
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:09.450033+00:00
-- url     : https://prove2.me/submissions/eb45def6-3eeb-4161-8c3a-e2dd31738303

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem kwMul_add_left' {F : Type} [Field F] {t : ℕ} (K : Fin t → Subfield F) (ω : Fin t → F)
    (x x' y : F) : kwMul K ω (x + x') y = kwMul K ω x y + kwMul K ω x' y := by
  simp only [kwMul, mul_add, add_mul, map_add, Subfield.coe_add, Finset.sum_add_distrib]
  ring

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {F : Type} [Field F] {t : ℕ} (K : Fin t → Subfield F) (ω : Fin t → F)
    (x x' y : F) : kwMul K ω (x + x') y = kwMul K ω x y + kwMul K ω x' y :=
  kwMul_add_left' K ω x x' y
