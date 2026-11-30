-- Prove2me | solution 1 for GlobalTheory.T.finiteLength_lattice_projection_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:08.494036+00:00
-- url     : https://prove2.me/submissions/99c5f633-034e-48d9-976b-f66c01117849

import Mathlib
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthLatticeProjectionQuotient
import Mathlib
import Definitions.hex_a9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthLatticeProjectionQuotientStatement
import Theorems.hex_37.hex_6c.Thm_GlobalTheory_finiteLength_projection_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K V : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] (L : Submodule O V) (G B : Submodule K V), L.FG → Disjoint G B → Module.length O (↥(G.restrictScalars O ⊓ (L ⊔ B.restrictScalars O)) ⧸ (L ⊓ G.restrictScalars O).comap (G.restrictScalars O ⊓ (L ⊔ B.restrictScalars O)).subtype) ≠ ⊤ ∨ ¬ (Submodule.span K (L : Set V) = ⊤ ∧ G ⊔ B = ⊤) := by
  first | exact @GlobalTheory.finiteLength_projection_quotient | exact GlobalTheory.finiteLength_projection_quotient | (intros; apply GlobalTheory.finiteLength_projection_quotient <;> assumption)
end _root_.GlobalTheory.T
