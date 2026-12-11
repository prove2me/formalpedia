-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.regime2a_pd_quad_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:12:56.405311+00:00
-- url     : https://prove2.me/submissions/5df75652-b6b6-4236-ae0d-98695767d53d

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (eps s : Int) (he : 0 ≤ eps) (hs : 0 ≤ s)
    (hne : eps ≠ 0 ∨ s ≠ 0) :
    0 < 17 * (eps * eps) + 18 * (eps * s) + 2 * (s * s) := by
  have h1 : 0 ≤ eps * eps := Int.mul_nonneg he he
  have h2 : 0 ≤ s * s := Int.mul_nonneg hs hs
  have h3 : 0 ≤ eps * s := Int.mul_nonneg he hs
  cases hne with
  | inl he0 =>
    have hpos : 0 < eps := by omega
    have hsq : 0 < eps * eps := Int.mul_pos hpos hpos
    omega
  | inr hs0 =>
    have hpos : 0 < s := by omega
    have hsq : 0 < s * s := Int.mul_pos hpos hpos
    omega
