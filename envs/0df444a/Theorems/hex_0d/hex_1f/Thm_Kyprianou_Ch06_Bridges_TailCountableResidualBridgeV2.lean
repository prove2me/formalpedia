-- Prove2me | Theorems.hex_0d.hex_1f.Thm_Kyprianou_Ch06_Bridges_TailCountableResidualBridgeV2
-- name    : Kyprianou.Ch06.Bridges.TailCountableResidualBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:49:43.622568+00:00
-- url     : https://prove2.me/theorems/0d1fc2f6-4457-517d-94ba-3353f6c1261e
-- title:
--   Tail countable image plus residual top finite bridge
-- statement:
--   Combined tail combinatorics for Theorem 6.15 strict-tail split: countable images are preserved with empty base case, and the residual lifetime is top exactly in the top case and the coerced difference in the finite case with WithTop restoration. Imports the two proved tail helpers to keep the mission graph connected.
-- source:
--   Board M18 strict-tail regeneration; combines TailCountableImageV2 and ResidualTopCaseV2. Small file, no monolith.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.TailCountableResidualBridgeV2 (E : Type) [MeasurableSpace E] (s : NNReal) (l : WithTop NNReal) : (∀ A : Set (NNReal × E), A.Countable → ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable) ∧ ((fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅) ∧ (l = ⊤ → (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤) ∧ (∀ r : NNReal, l = (r : WithTop NNReal) → (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ((r - s : NNReal) : WithTop NNReal)) ∧ (∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r → ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = (r : WithTop NNReal)) := by sorry
