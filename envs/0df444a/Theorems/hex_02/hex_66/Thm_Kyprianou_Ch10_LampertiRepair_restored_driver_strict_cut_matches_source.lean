-- Prove2me | Theorems.hex_02.hex_66.Thm_Kyprianou_Ch10_LampertiRepair_restored_driver_strict_cut_matches_source
-- name    : Kyprianou.Ch10.LampertiRepair.restored_driver_strict_cut_matches_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:06:58.7562+00:00
-- url     : https://prove2.me/theorems/02664217-99cc-5037-9320-7830f450c78b
-- title:
--   The genuine restored strict cut reproduces the original stopped population readout
-- statement:
--   The encoded bad-mark cut is the same minimum of strict downcrossing and external killing; decode the resulting equality at every time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.restored_driver_strict_cut_matches_source (X : Time → ℝ) (ζ : Mass) (V : Time → ℝ × ℝ)
    (Y : Time → Option ℝ) (l : Mass)
    (hX : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hRay : ∀ t : Time, V t = if (t : Mass) < ζ then (X t,0) else (0,1))
    (hCut : l = sInf {t : Mass | t ≠ ⊤ ∧ ((V t.toNNReal).2 ≠ 0 ∨ (V t.toNNReal).1 < 0)})
    (hSource : ∀ t : Time, encodeKilled (Y t) = if (t : Mass) < l then V t else (0,1)) :
    ∀ t : Time,
      Killing.atLifetime (fun s (_ : Unit) => X s)
        (Killing.firstLifetime (Levy.firstStrictNegative (fun s (_ : Unit) => X s)) (fun _ => ζ)) t () = Y t := by sorry
