-- Prove2me | Theorems.hex_3e.hex_25.Thm_Kyprianou_Ch10_LampertiRepair_strict_spliced_readout_is_original_reverse_mass
-- name    : Kyprianou.Ch10.LampertiRepair.strict_spliced_readout_is_original_reverse_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:20:45.423482+00:00
-- url     : https://prove2.me/theorems/3e257bd5-4a2f-5e87-bf9d-fec4671de2d5
-- title:
--   The strict cut of the splice preserves all original positive finite reverse observations
-- statement:
--   A splice starts only at the terminal zero, and the stopped readout is the missing mark at either actual terminal endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.strict_spliced_readout_is_original_reverse_mass (V : Time → Mass) (L L₀ : Mass) (Z : Bool)
    (X : Time → ℝ) (ζ : Mass)
    (hCl : L₀ = if Z then L else ⊤)
    (hPre : ∀ t : Time, (t : Mass) < L → V t ≠ 0 ∧ V t ≠ ⊤)
    (hPost : ∀ t : Time, L ≤ (t : Mass) → V t = if Z then 0 else ⊤) :
    let W (t : Time) :=
      if L₀ < (t : Mass) then
        let d := t - L₀.toNNReal
        encodeKilled (Killing.atLifetime (fun s (_ : Unit) => X s) (fun _ => ζ) d ())
      else
        if V t = ⊤ then ((0,1) : ℝ × ℝ) else ((V t).toReal,0)
    ∀ t : Time,
      (if (t : Mass) < L then W t else (0,1)) =
        encodeKilled (if V t = 0 ∨ V t = ⊤ then none else some (V t).toReal) := by sorry
