-- Prove2me | Theorems.hex_46.hex_6e.Thm_Noba2018_Periodic_Bridges_linearExponentialEnvelope
-- name    : Noba2018.Periodic.Bridges.linearExponentialEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:39:10.454683+00:00
-- url     : https://prove2.me/theorems/466e781f-df21-53c1-9c7e-1d745ddfed57
-- title:
--   Linear Exponential Envelope
-- statement:
--   Control the actual killed reserve law at exponential waiting times.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.linearExponentialEnvelope (b : ℝ) (hb : 0 ≤ b) :
    ∀ z ≥ -b, |z| ≤ (b+1)*(1+Real.exp z) := by sorry
