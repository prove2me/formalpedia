-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.exists_affine_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:54:43.745005+00:00
-- url     : https://prove2.me/submissions/26138cf6-5382-4b20-b5ae-41bd5fe36660

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_96.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtCharts
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_ZH_UFib_gm_refinePull
import Theorems.hex_2c.hex_e0.Thm_GlobalTheory_ZH_UFib_refinePull_isLB
import Theorems.hex_1e.hex_9c.Thm_GlobalTheory_ZH_UFib_exists_mem_splitChart
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib
namespace GlobalTheory.ZH.UFib
theorem _root_.solution : ∀ (S : Scheme.{0}) (E : SplitExt S) (Y : Scheme.{0}) (A : LB Y), A.IsLB → ∀ π : E.B.left ⟶ Y, ∃ N₀ : LB E.B.left, N₀.IsLB ∧ (∀ l, IsAffineOpen (N₀.U l)) ∧ (∀ l, ∃ j, N₀.U l ≤ E.chart j) ∧ Nonempty (ChartPull N₀ A π) := by
  intro S E Y A hA π
  have key : ∀ y : E.B.left, ∃ (V : E.B.left.Opens) (i : A.ι), y ∈ V ∧ IsAffineOpen V ∧ V ≤ π ⁻¹ᵁ A.U i ∧
      ∃ j, V ≤ E.chart j := fun y => by
    obtain ⟨i, hi⟩ := exists_chart hA (π y)
    obtain ⟨j, hj⟩ := exists_mem_splitChart E y
    obtain ⟨V, hV, hy, hle⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := π ⁻¹ᵁ A.U i ⊓ E.chart j) ⟨hi, hj⟩
    exact ⟨V, i, hy, hV, fun z hz => (hle hz).1, j, fun z hz => (hle hz).2⟩
  choose V idx hy haff le hch using key
  refine ⟨refinePull A π V idx le, refinePull_isLB A hA π V idx le ?_, haff, hch,
    ⟨⟨idx, le, fun y l l' h h' => gm_refinePull A π V idx le y l l' h h'⟩⟩⟩
  exact eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hy y⟩
end GlobalTheory.ZH.UFib
