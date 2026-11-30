-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.Dl0_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:12.26912+00:00
-- url     : https://prove2.me/submissions/5c361e2f-b16e-4e66-ae48-ae533e0ee52b

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_42.hex_90.Thm_Formalism_MainNotions_G_Inhab_deltaLTw_le_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (m : ℕ) (Λ : Submodule R (Fin (m + 1) → K)) (hΛ : IsLattice R Λ) :
    Dl0 R m 0 Λ ≤ Submodule.span R {1} := by
  obtain ⟨g, hg, rfl⟩ := hΛ
  unfold Dl0
  rw [if_pos (show Antitone (0 : Fin (m + 1) → ℤ) from fun _ _ _ => le_rfl)]
  exact (iInf₂_le g ⟨hg, rfl⟩).trans (deltaLTw_le_const R K m g hg)
end Formalism.MainNotions.G.Inhab
