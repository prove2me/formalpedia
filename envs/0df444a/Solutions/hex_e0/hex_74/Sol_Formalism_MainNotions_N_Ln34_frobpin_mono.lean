-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobpin_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:58.825322+00:00
-- url     : https://prove2.me/submissions/1717dbbe-0bee-464b-ad45-8ba5c3fb2b3a

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (I : Ideal A) {m k : ℕ} (h : m ≤ k) {y : M}
    (hy : y ∈ (I ^ k • ⊤ : Submodule A M)) : y ∈ (I ^ m • ⊤ : Submodule A M) :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h) hy
end Formalism.MainNotions.N.Ln34
