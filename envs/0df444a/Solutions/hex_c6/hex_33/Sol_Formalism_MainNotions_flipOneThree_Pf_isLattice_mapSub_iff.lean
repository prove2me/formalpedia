-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.isLattice_mapSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:42.268025+00:00
-- url     : https://prove2.me/submissions/c193166b-7138-4895-82c4-45ffdc6be5cc

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Theorems.hex_ed.hex_57.Thm_Formalism_MainNotions_flipOneThree_Pf_isLattice_mapSub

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
theorem _root_.solution (L : Submodule R₁ (Fin k → F₁)) : IsLattice R₁ L ↔ IsLattice R₂ (mapSub J L) :=
  ⟨isLattice_mapSub J, fun h => by have := isLattice_mapSub J.symm h; rwa [mapSub_symm] at this⟩
end Formalism.MainNotions.flipOneThree.Pf
