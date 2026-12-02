-- Prove2me | Theorems.hex_34.hex_63.Thm_APFB07b_no_unique_minimum_of_moving_symmetry
-- name    : APFB07b.no_unique_minimum_of_moving_symmetry
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T20:08:35.868439+00:00
-- url     : https://prove2.me/theorems/346346c8-021c-4a1b-9cf1-a538e50a35c6
-- title:
--   A universally moving admissibility- and cost-preserving map excludes uniqueness
-- statement:
--   Fix a configuration space, its admissible configurations and their real-valued cost. Suppose a map sends each admissible configuration to an admissible configuration, preserves the cost of every configuration and moves every admissible configuration. Then there cannot be exactly one admissible configuration attaining the least cost. The conclusion also allows the least cost to be unattained.
-- source:
--   ['C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/source/Theorems/Thm_APFB07b_unique_minimum_symmetry_and_variation.lean:65 (source SHA256 adf52b438bdaaa3d1639c93dd12ea342c0c189ab1e3ef403254b80debf4d395e; APFB07b.no_unique_minimum_of_moving_symmetry)', 'C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/reviews/rv2_v66_v22_review.json (SHA256 365ce42aeeada41fa76b7443fe2b5af6017c7fdeb2bb28169266b6dbba622948; modules[Theorems.Thm_APFB07b_unique_minimum_symmetry_and_variation].declarations[APFB07b.no_unique_minimum_of_moving_symmetry])']

import Definitions.hex_e9.hex_96.Def_APF_B07a_DeclaredInput
import Definitions.hex_ab.hex_5c.Def_APF_B07b_DeclaredInput
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
namespace APFB07b
end APFB07b
open APFB07b
variable {Configuration : Type*}

theorem APFB07b.no_unique_minimum_of_moving_symmetry (adm : Configuration → Prop)
    (cost : Configuration → ℝ) (sigma : Configuration → Configuration)
    (hadm : ∀ G, adm G → adm (sigma G)) (hcost : ∀ G, cost (sigma G) = cost G)
    (hmove : ∀ G, adm G → sigma G ≠ G) :
    ¬ ∃ G, IsMinimum adm cost G ∧ ∀ H, IsMinimum adm cost H → H = G := by sorry
