-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.pts_matAct_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:56.14337+00:00
-- url     : https://prove2.me/submissions/3bf478b0-cdd4-41f9-8d28-7eebef02740d

import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul
import Theorems.hex_0f.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_matAct
import Theorems.hex_0a.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matActC_eq
import Theorems.hex_8e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_eq_zero_iff
import Theorems.hex_d3.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_linSub
import Theorems.hex_1a.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isHomogeneous_linSub
import Theorems.hex_88.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_mem_pts_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {J : Type} [Fintype J] {Ω : Type*} [Field Ω] [CharZero Ω]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (x : J → Ω) (A : Matrix J J ℚ) (hA : IsInvMat A) (z : J → ℂ) :
    matActC A z ∈ pts (coordIdeal ℤ (matAct A x)) ↔ z ∈ pts (coordIdeal ℤ x) := by
  classical
  obtain ⟨B, -, hBA⟩ := isInvMat_mul hA
  have hne : matAct A z ≠ 0 ↔ z ≠ 0 := not_congr (matAct_eq_zero_iff hBA z)
  rw [mem_pts_iff, mem_pts_iff, matActC_eq, hne]
  refine and_congr_right fun _ => ⟨fun H n g hg hx => ?_, fun H n g hg hx => ?_⟩
  · have h1 := H n (linSub B g) (isHomogeneous_linSub B hg)
      (by rw [aeval_linSub, matAct_matAct hBA, hx])
    rwa [aeval_linSub, matAct_matAct hBA] at h1
  · rw [← aeval_linSub] at hx ⊢
    exact H n _ (isHomogeneous_linSub A hg) hx
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
