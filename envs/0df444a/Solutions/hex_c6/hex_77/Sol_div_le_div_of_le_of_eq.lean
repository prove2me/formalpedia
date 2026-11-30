-- Prove2me | solution 1 for div_le_div_of_le_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:26:49.038941+00:00
-- url     : https://prove2.me/submissions/81d1930b-9a10-45bd-8fe0-b28654e834a6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem solution {a b c d : ENNReal} (h1 : a ≤ b) (h2 : c = d) : a / c ≤ b / d := by
  subst h2
  gcongr
