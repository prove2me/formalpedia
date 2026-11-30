-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankInverseBounds.rank_eq_zero_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:44.64151+00:00
-- url     : https://prove2.me/submissions/45048db4-b323-4dde-a925-4e4605e20b15

import Mathlib
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankInverseBounds
open Module
open scoped Classical
variable {O V : Type*} [CommRing O] [IsDomain O] [AddCommGroup V] [Module O V]
namespace Formalism.MainNotions.N.Ln34.RankInverseBounds
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module O M] (a : O) (ha : a ≠ 0)
    (h : ∀ x : M, a • x = 0) : Module.rank O M = 0 := by
  first
  | exact rank_eq_zero_iff.mpr fun x => ⟨a, ha, h x⟩
  | exact (rank_eq_zero_iff (R := O) (M := M)).mpr fun x => ⟨a, ha, h x⟩
end Formalism.MainNotions.N.Ln34.RankInverseBounds
