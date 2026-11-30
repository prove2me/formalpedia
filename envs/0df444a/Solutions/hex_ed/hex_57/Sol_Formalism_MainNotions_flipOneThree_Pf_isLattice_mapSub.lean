-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.isLattice_mapSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:45.952658+00:00
-- url     : https://prove2.me/submissions/e09d8302-770e-4b6a-9893-1903f533640c

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Theorems.hex_b2.hex_54.Thm_Formalism_MainNotions_flipOneThree_Pf_mapSub_colSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {R₁ F₁ R₂ F₂ : Type} [CommRing R₁] [Field F₁] [Algebra R₁ F₁] [CommRing R₂] [Field F₂] [Algebra R₂ F₂]
variable (J : Iso2 R₁ F₁ R₂ F₂) {k : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {L : Submodule R₁ (Fin k → F₁)} (h : IsLattice R₁ L) : IsLattice R₂ (mapSub J L) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.map J.φF, ?_, mapSub_colSpan J g⟩
  have : (g.map J.φF).det = J.φF g.det := by
    exact (RingHom.map_det (J.φF : F₁ →+* F₂) g).symm
  rw [this]
  exact hg.map J.φF
end Formalism.MainNotions.flipOneThree.Pf
