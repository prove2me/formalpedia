-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.otherE_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:37.81928+00:00
-- url     : https://prove2.me/submissions/1ce00c93-0d9d-4052-bafd-b0177868116e

import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Definitions.hex_e3.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OtherEFree
import Theorems.hex_48.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_freeV_of_vars
import Theorems.hex_b7.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_pow
import Theorems.hex_51.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_prod
import Theorems.hex_04.hex_45.Thm_Formalism_MainNotions_G_Joints_nv_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : BlockData N} (hT : TieOK D) (j : Fin D.T.t → ℕ) (i : Fin D.T.t) {v : BVar N r D.T.t}
    (h : ∀ i', i' ≠ i → v ∉ (D.Ehat O (r := r) i').vars) : FreeV v (otherE O r D j i) := by
  classical
  unfold otherE
  exact freeV_of_vars (nv_prod _ fun i' hi' => nv_pow (h i' (Finset.ne_of_mem_erase hi')) _)
end Formalism.MainNotions.ColumnSystems.Pf
