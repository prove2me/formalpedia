-- Prove2me | Theorems.hex_05.hex_2d.Thm_Kyprianou_Ch05_compactApproximationSqueeze
-- name    : Kyprianou.Ch05.compactApproximationSqueeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:58:08.784842+00:00
-- url     : https://prove2.me/theorems/052df225-bf3c-42ea-9ae8-067c27cc3905
-- title:
--   compactApproximationSqueeze
-- statement:
--   Convergence of arbitrarily close approximating functions implies convergence to the approximated limit.
-- source:
--   Kyprianou (2006), Theorem 5.13, compact moment proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.compactApproximationSqueeze
    {I : Type} (l : Filter I) (f : I → Real) (a : Real)
    (h : ∀ ε : Real, 0 < ε → ∃ (g : I → Real) (b : Real),
      Tendsto g l (nhds b) ∧
      (∀ᶠ i in l, |f i - g i| ≤ ε) ∧ |a-b| ≤ ε) :
    Tendsto f l (nhds a) := by sorry
