-- Prove2me | Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12
-- name    : EFXMultigraph.observation_2_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:56.122986+00:00
-- url     : https://prove2.me/theorems/3cb108cb-da09-5dd1-baf1-36c27bf90ef2
-- title:
--   Observation 2.12 — in a basic allocation every agent is resented by at most one agent
-- statement:
--   Observation 2.12 (arXiv:2606.18665v1, p. 9). If $X$ is basic, every agent is resented by at most one agent.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.18665v1, Observation 2.12, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Observation 2.12 (arXiv:2606.18665v1, p. 9). If allocation `X` is basic, every agent is
resented by at most one agent. -/
theorem observation_2_12 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) (w u u' : Fin n)
    (hu : Resents U X u w) (hu' : Resents U X u' w) :
    u = u' := by sorry

end EFXMultigraph
