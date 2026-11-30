-- Prove2me | solution 1 for FractionEqualities.frac_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:29.657671+00:00
-- url     : https://prove2.me/submissions/7aaf4354-c0f9-4d4d-9839-4d247e460337

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open FractionEqualities
namespace FractionEqualities
theorem _root_.solution {a b c : ℝ} (hb : b ≠ 0) : (a / b) * (b / c) = a / c := by
  by_cases hc : c = 0
  · simp [hc]
  · field_simp [hb, hc]
end FractionEqualities
