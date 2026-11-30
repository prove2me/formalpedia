-- Prove2me | Theorems.hex_35.hex_f0.Thm_Kyprianou_Ch05_positiveScaleRatioLimitsPowerV1
-- name    : Kyprianou.Ch05.positiveScaleRatioLimitsPowerV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:03:16.740471+00:00
-- url     : https://prove2.me/theorems/35f0b6fc-34be-507f-b6bb-ebf91409e1cd
-- title:
--   All positive scale ratio limits of a monotone sublinear scaling function form a regular power
-- statement:
--   All positive scale ratio limits of a monotone sublinear scaling function form a regular power
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveScaleRatioLimitsPowerV1 (Phi : Real → Real) (l : Filter Real) [NeBot l]
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ x, 0 < x → 0 < Phi x)
    (hscale : ∀ a, 0 < a → Tendsto (fun x => a*x) l l)
    (hm : MonotoneOn Phi (Ioi 0))
    (hb : ∀ a x, 1 ≤ a → 0 < x → Phi (a*x) ≤ a*Phi x)
    (h : ∀ a, 1 ≤ a → ∃ r : Real, 0 < r ∧
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds r)) :
    ∃ alpha ∈ Icc (0 : Real) 1, ∀ a, 0 < a →
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds (a^alpha)) := by sorry
