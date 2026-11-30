-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.Hten_le_ccInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:14:07.855152+00:00
-- url     : https://prove2.me/submissions/1994bc84-eec0-4840-ae7c-643785c9087c

import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Theorems.hex_a9.hex_15.Thm_Formalism_MainNotions_G_Inhab_H0_zero_le_ccInt_of_isLattice
import Theorems.hex_32.hex_db.Thm_Formalism_MainNotions_G_Inhab_tensorLat_le_ccInt
import Theorems.hex_63.hex_c6.Thm_Formalism_MainNotions_G_Inhab_lamAt_zero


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
theorem _root_.solution {n' m : ℕ} (Λ : Fin n' → Submodule R (Fin (m + 1) → K)) (hΛ : ∀ s, IsLattice R (Λ s)) :
    Hten R (fun _ _ => 0 : Fin n' → Fin (m + 1) → ℤ) Λ ≤ ccInt R K _ := by
  unfold Hten
  refine tensorLat_le_ccInt R K _ fun s => ?_
  rw [lamAt_zero]
  exact H0_zero_le_ccInt_of_isLattice R K m _ (hΛ s)
end Formalism.MainNotions.G.Inhab
