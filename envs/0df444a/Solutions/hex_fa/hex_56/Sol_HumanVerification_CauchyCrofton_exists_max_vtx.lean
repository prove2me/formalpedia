-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.exists_max_vtx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:59:43.065953+00:00
-- url     : https://prove2.me/submissions/264f599f-07a0-4402-80a5-1f8e24533f9b

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_f3.hex_20.Thm_HumanVerification_CauchyCrofton_exists_fin_vtx_eq


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) (A : AngleSystem) (u : Point2) :
    ∃ j : ℤ, ∀ k : ℤ, (inner ℝ (vtx K A k) u : ℝ) ≤ (inner ℝ (vtx K A j) u : ℝ) := by
  classical
  have hne : (Finset.univ : Finset (Fin A.m)).Nonempty :=
    ⟨⟨0, A.m_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin A.m))
    (fun i : Fin A.m => (inner ℝ (vtx K A (i : ℤ)) u : ℝ)) hne
  refine ⟨(i0 : ℤ), fun k => ?_⟩
  obtain ⟨i, hi⟩ := exists_fin_vtx_eq (K := K) (A := A) k
  rw [← hi]
  exact hi0 i (Finset.mem_univ i)
end HumanVerification.CauchyCrofton
