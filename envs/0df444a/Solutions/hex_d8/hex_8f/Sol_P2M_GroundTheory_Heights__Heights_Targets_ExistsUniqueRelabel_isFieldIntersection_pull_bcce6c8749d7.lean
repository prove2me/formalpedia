-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isFieldIntersection_pull_bcce6c8749d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T04:52:58.216184+00:00
-- url     : https://prove2.me/submissions/bd833475-a68e-45d4-898d-d4eded5c38f2

import Mathlib
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Theorems.hex_17.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isProjVarF_map_d543f58a5dc1
import Theorems.hex_d5.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRatSection_map_a9982070c18a
import Theorems.hex_f9.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ratDiv_map_64803beba3bf
import Theorems.hex_c7.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_cycEval_map_87059aec3247
import Theorems.hex_d5.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isChart_map_a98f636a4476
import Theorems.hex_2f.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ptDeg_map_8a1763d69c18
import Theorems.hex_3e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_snoc_comp_ff079f75d740
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]
variable (e : K ≃ K') (σ : (Σ k, ι k) ≃ (Σ k', ι' k')) (hσ : ∀ p, (σ p).1 = e p.1)
include hσ
namespace GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
theorem _root_.solution {I' : IFamily F ι'} (hI' : IsFieldIntersection I') :
    IsFieldIntersection (pullFamily e σ I') := by
  refine ⟨fun V L i hV hi => ?_, fun V n L A f g hV hs => ?_⟩
  · have := hI'.1 (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) (fun j => L j ∘ e.symm)
      (chartMap e σ hσ i) (isProjVarF_map e σ hσ hV) (isChart_map e σ hσ hi)
    rw [pullFamily, this, ptDeg_map]
  · have := hI'.2 (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) n (fun j => L j ∘ e.symm)
      (A ∘ e.symm) (ren σ f) (ren σ g) (isProjVarF_map e σ hσ hV) (isRatSection_map e σ hσ hs)
    simp only [pullFamily]
    rw [snoc_comp, this, ratDiv_map e σ hσ, cycEval_map]
    rfl
end GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
