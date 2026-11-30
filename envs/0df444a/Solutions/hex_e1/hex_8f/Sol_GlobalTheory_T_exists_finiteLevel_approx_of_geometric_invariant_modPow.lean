-- Prove2me | solution 1 for GlobalTheory.T.exists_finiteLevel_approx_of_geometric_invariant_modPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:16.165716+00:00
-- url     : https://prove2.me/submissions/5db42d3b-c1e1-408f-98a1-ad77cb046069

import Mathlib
import Definitions.hex_8c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPo
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Theorems.hex_f2.hex_a8.Thm_GlobalTheory_K5_geo_invariants_from_finite_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ (T : Tower p Ω) (k j : ℕ), 1 ≤ j → ∀ x : Ω, IsInt p x →
  (∀ g ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n, Cong p k (g x) x) →
  ∃ y : Ω, IsInt p y ∧ (∃ N, ∀ g ∈ Ggeo p Ω ⊓ MulAction.stabilizer (Gal p Ω) (T.qq N), g y = y) ∧
    Cong p k ((T.ζ j - 1) * x) y := by
  first | exact @GlobalTheory.K5.geo_invariants_from_finite_level | exact GlobalTheory.K5.geo_invariants_from_finite_level | (intros; apply GlobalTheory.K5.geo_invariants_from_finite_level <;> assumption)
end _root_.GlobalTheory.T
