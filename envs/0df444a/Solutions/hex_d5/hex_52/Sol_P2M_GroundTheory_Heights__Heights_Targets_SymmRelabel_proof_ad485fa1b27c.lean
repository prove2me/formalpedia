-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_SymmRelabel_proof_ad485fa1b27c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:15.264075+00:00
-- url     : https://prove2.me/submissions/e17e15df-cf23-4ce3-9b38-9289a462924d

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_2f.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSymmRelabel
import Definitions.hex_5b.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_RelabelTransport
import Definitions.hex_c0.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_IntNumCompPerm
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_42.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_comap_map_91dd5e903145
import Theorems.hex_fa.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_isFieldIntersection_pull_849c0bae3c2d
import Theorems.hex_e9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_isProjVarF_map_iff_c536fdc6a750
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w v' w'
namespace GroundTheory.Heights₂.Heights.Targets
namespace SymmRelabel
theorem _root_.solution : SymmRelabel.Statement.{u, v, w, v', w'} := by
  intro F _ K _ ι _ K' _ ι' _ e h hS I hI V n L σ hV
  have key := hS _ (Relabel.isFieldIntersection_pull e h hI) (V.map (Relabel.ringEquiv F e h)) n
    (fun j => L j ∘ e.symm) σ ((Relabel.isProjVarF_map_iff e h V n).2 hV)
  have hL : ∀ L₀ : Fin n → K → ℤ, (fun j => (fun j => L₀ j ∘ e.symm) j ∘ e) = L₀ := fun L₀ => by
    funext j k
    simp
  simp only [Relabel.pullFamily, Relabel.comap_map] at key
  have h1 := hL (L ∘ σ)
  have h2 := hL L
  simp only [Function.comp_apply] at h1 h2 key
  rw [h1, h2] at key
  exact key
end SymmRelabel
end GroundTheory.Heights₂.Heights.Targets
