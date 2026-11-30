-- Prove2me | solution 1 for Fraction.ofPos_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:34.297165+00:00
-- url     : https://prove2.me/submissions/99574783-c81b-4b25-bb5b-d2b59725c6a6

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Theorems.hex_af.hex_46.Thm_Fraction_pos_of_pos

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {n : ℕ} (hn : 0 < n) : 0 < ofPos hn := pos_of_pos zero_lt_one (Nat.succ_le_iff.mpr hn)
end Fraction
