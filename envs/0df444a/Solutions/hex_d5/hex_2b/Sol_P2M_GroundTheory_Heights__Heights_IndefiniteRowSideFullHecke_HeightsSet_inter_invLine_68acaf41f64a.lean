-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_invLine_68acaf41f64a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:42.405543+00:00
-- url     : https://prove2.me/submissions/2e345483-939f-4d1d-a100-d118f13e0ebb

import Mathlib
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_04.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Imports
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Theorems.hex_9e.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_invLine_08664d56f432
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_ca.hex_55.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_tensor_4ba53c5a7da7
import Theorems.hex_f2.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_tensor_535c04646f1c
import Theorems.hex_ba.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_congr_ceb4d35ede4b
import Theorems.hex_1f.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_constLine_one_7af018afcf63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → Geo.HermLine ι) → ℝ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution (hI : IsIntersectionFamily I) {W : Ideal (MRing ι)} (hW : IsArithVar W 1)
    {A : Geo.HermLine ι} (hA : IsSmoothHerm A) : I W 1 ![invLine A] = -I W 1 ![A] := by
  have h1 := inter_tensor I hI hW hA (isSmoothHerm_invLine hA)
  have h2 : I W 1 ![A.tensor (invLine A)] = I W 1 ![constLine 1 one_pos] :=
    inter_congr I hI hW (isSmoothHerm_tensor hA (isSmoothHerm_invLine hA))
      (isSmoothHerm_constLine 1 one_pos) (d := 0)
      (fun k ↦ by simp [Geo.HermLine.tensor, invLine]) (fun k ↦ rfl)
      (fun z hz ↦ by
        simp only [Geo.HermLine.tensor, invLine, constLine]
        exact mul_inv_cancel₀ (A.pos z hz.1).ne')
  rw [inter_constLine_one I hI hW] at h2
  linarith
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
