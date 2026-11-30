-- Prove2me | solution 1 for GlobalTheory.RepUniq.exists_affine_secCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:02:24.733307+00:00
-- url     : https://prove2.me/submissions/0678a895-853c-4213-a2a6-15a49af82c01

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_52.hex_10.Thm_GlobalTheory_RepUniq_frame_chart
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_80.hex_4c.Thm_GlobalTheory_RepUniq_secCoord_of_frame
import Theorems.hex_6f.hex_e2.Thm_GlobalTheory_RepUniq_fromSpec_appLE_top
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
variable {M : LB X} {th : σ → M.Sec} {M' : LB X'} {th' : σ → M'.Sec} {M'' : LB X''} {th'' : σ → M''.Sec}
  {x : T ⟶ X} {x' : T ⟶ X'} {x'' : T ⟶ X''}
namespace GlobalTheory.RepUniq
theorem _root_.solution (hM : M.IsLB) (th : σ → M.Sec) (x : T ⟶ X) (t : T) :
    ∃ (W : T.Opens) (hW : IsAffineOpen W) (j : M.ι) (h : W ≤ x ⁻¹ᵁ M.U j), t ∈ W ∧
      SecCoord (R := Γ(T, W)) M th (hW.fromSpec ≫ x) fun i => (x.appLE _ W h).hom ((th i).f j) := by
  obtain ⟨j, hj⟩ := LB.mem_of_cover hM (x t)
  obtain ⟨W, hW, ht, h⟩ := exists_isAffineOpen_mem_and_subset (U := x ⁻¹ᵁ M.U j) (x := t) hj
  refine ⟨W, hW, j, h, ht, secCoord_of_frame hM ?_⟩
  have := (frame_chart (th := th) j h).comp hW.fromSpec hW.fromSpec_preimage_self.ge
  rw [fromSpec_appLE_top] at this
  exact this
end GlobalTheory.RepUniq
