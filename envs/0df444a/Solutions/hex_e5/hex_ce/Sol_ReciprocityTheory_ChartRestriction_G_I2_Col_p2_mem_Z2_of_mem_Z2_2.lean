-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.p2_mem_Z2_of_mem_Z2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:00.381148+00:00
-- url     : https://prove2.me/submissions/c8286fdb-a7b6-4e4a-8d53-5b8c5f9ca580

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_coord_proj_two
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_eq_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v : EuclideanSpace ℂ ι) : p2 K v ∈ V2 K := by
  show p2 K v ∈ (span1 K)ᗮ
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [← Hf_eq_inner]
    exact coord_proj_two hK k v
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
end ReciprocityTheory.ChartRestriction.G.I2.Col
