-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.chain_pol_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:38:14.839602+00:00
-- url     : https://prove2.me/submissions/24babd66-0df0-46f5-ad8a-8d589aa600dc

import Definitions.hex_61.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreSys
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Theorems.hex_de.hex_e4.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_C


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
open Formalism.MainNotions.G MvPolynomial
attribute [instance] PreSys.finC PreSys.finM
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (K : Type) [CommRing K] {ι : Type} {n : ℕ} : (1 : MvPolynomial (ι × Fin n) K) ∈ Pol K n (fun _ : ι => 0) := by
  have h := Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_C K (ι := ι) (n := n) (1 : K)
  rw [C_1] at h
  exact h
end Formalism.MainNotions.ColumnSystems.Pf
