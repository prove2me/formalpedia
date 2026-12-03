-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Det.irrIffSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:02:48.939204+00:00
-- url     : https://prove2.me/submissions/5d255e97-dd19-47eb-9059-dc267e266fff

import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_72.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrIffSpan
import Definitions.hex_96.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_IrrIffSpan
import Theorems.hex_39.hex_ba.Thm_UpperTheory_Reformulated_B_Qe4_irrIffSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
namespace UpperTheory.V.AlgebraTools.Det
theorem _root_.solution :
    ∀ {K G ι : Type} [Field K] [IsAlgClosed K] [Group G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι K),
    (∀ N : Submodule K (ι → K), (∀ g, ∀ v ∈ N, ρ g *ᵥ v ∈ N) → N = ⊥ ∨ N = ⊤) ↔ Submodule.span K (Set.range ρ) = ⊤ :=
  _root_.UpperTheory.Reformulated.B.Qe4.irrIffSpan
end UpperTheory.V.AlgebraTools.Det
