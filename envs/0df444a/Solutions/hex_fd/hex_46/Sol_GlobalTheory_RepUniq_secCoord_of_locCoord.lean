-- Prove2me | solution 1 for GlobalTheory.RepUniq.secCoord_of_locCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:51:02.798219+00:00
-- url     : https://prove2.me/submissions/fb7c8d76-a867-4f00-ae90-df01d5c31ef3

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_52.hex_10.Thm_GlobalTheory_RepUniq_frame_chart
import Theorems.hex_01.hex_fa.Thm_GlobalTheory_RepUniq_resG_pull_g
import Theorems.hex_51.hex_05.Thm_GlobalTheory_RepUniq_noZero_of_span
import Theorems.hex_c6.hex_a6.Thm_GlobalTheory_RepUniq_span_map_eq_top
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE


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
variable {A : Type} [CommRing A]
namespace GlobalTheory.RepUniq
theorem _root_.solution {x : Sp A ⟶ X} {v : σ → A} (hv : Ideal.span (Set.range v) = ⊤)
    (H : LocCoord M th x (fn v)) : SecCoord M th x v := by
  have nz : NoZero (fn v) := noZero_of_span (span_map_eq_top _ hv)
  have key : ∀ j : PUnit → M.ι, ∃ u : Γ(Sp A, (M.pull x).U j), IsUnit u ∧ ∀ i,
      (x.appLE _ _ (pull_U M x j).le).hom ((th i).f (j ⟨⟩)) = u * resG _ le_top (fn v i) := fun j =>
    (nz.res le_top).glue fun t ht => by
      obtain ⟨W, hW, h₁⟩ := H t
      obtain ⟨c, hc, e⟩ := (h₁.res (inf_le_left : W ⊓ (M.pull x).U j ≤ W)).ratio
        ((frame_chart (j ⟨⟩) (pull_U M x j).le).res inf_le_right)
      exact ⟨W ⊓ (M.pull x).U j, inf_le_right, ⟨hW, ht⟩, c, hc, fun i => (e i).trans (by
        rw [resG_resG, resG_resG])⟩
  choose u hu e using key
  refine ⟨⟨fun j => (hu j).unit⟩, fun j k => Units.ext ?_, fun i j _ => (e j i).trans (mul_comm _ _)⟩
  change resG _ inf_le_left (u j) = ((M.pull x).g j k).val * resG _ inf_le_right (u k)
  refine (nz.res (le_top : (M.pull x).U j ⊓ (M.pull x).U k ≤ ⊤)).cancel fun i => ?_
  have e₁ := congrArg (resG _ (inf_le_left : (M.pull x).U j ⊓ (M.pull x).U k ≤ _)) (e j i)
  have e₂ := congrArg (resG _ (inf_le_right : (M.pull x).U j ⊓ (M.pull x).U k ≤ _)) (e k i)
  rw [map_mul, resG_resG, resG_appLE] at e₁ e₂
  have e₃ := resG_pull_g x j k (inf_le_left : (M.pull x).U j ⊓ (M.pull x).U k ≤ _) inf_le_right
  rw [resG_self] at e₃
  rw [← e₁, mul_assoc, ← e₂, e₃]
  exact appLE_compat _ _ _ _ _ _
end GlobalTheory.RepUniq
