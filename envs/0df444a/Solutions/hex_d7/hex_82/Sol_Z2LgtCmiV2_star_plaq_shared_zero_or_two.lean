-- Prove2me | solution 1 for Z2LgtCmiV2.star_plaq_shared_zero_or_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:09:23.556948+00:00
-- url     : https://prove2.me/submissions/43a2d0f7-ade2-46e0-8961-9315b605233a

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution (vx vy px py : Nat) :
    starPlaqShared vx vy px py = 0 ∨ starPlaqShared vx vy px py = 2 := by
  unfold starPlaqShared starHitsH starHitsV plaqHitsH plaqHitsV
  by_cases h1 : vx = px <;> by_cases h2 : vx = px + 1 <;>
  by_cases h3 : vy = py <;> by_cases h4 : vy = py + 1 <;>
  simp_all <;> try omega
