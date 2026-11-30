-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.Low.cone_sets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:48.922377+00:00
-- url     : https://prove2.me/submissions/bf5b692b-5394-45c5-8c29-15b9caa940a9

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Theorems.hex_b8.hex_10.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_root
import Theorems.hex_ff.hex_fd.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}
namespace UpperTheory.V.Z.GSp4Splitting.Low
theorem _root_.solution (A B : Finset (Fin n)) (hc : A.card = B.card) (h : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → x < y) :
    Cone (∑ x ∈ A, ev x - ∑ y ∈ B, ev y) := by
  rw [← sum_sdiff_sub_sum_sdiff]
  have hd : (A \ B).card = (B \ A).card := card_sdiff_comm hc
  let φ := Finset.equivOfCardEq hd
  rw [← sum_coe_sort (A \ B), ← sum_coe_sort (B \ A), ← Equiv.sum_comp φ, ← sum_sub_distrib]
  refine cone_sum _ _ fun x _ => cone_root ?_
  have h1 := mem_sdiff.1 x.2
  have h2 := mem_sdiff.1 (φ x).2
  exact h _ h1.1 h1.2 _ h2.1 h2.2
end UpperTheory.V.Z.GSp4Splitting.Low
