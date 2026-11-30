-- Prove2me | solution 1 for GlobalTheory.ZH.WtGen.span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:08:03.950426+00:00
-- url     : https://prove2.me/submissions/5d9f24a7-6a4c-434e-9001-dce7bada8ccc

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupAlgebraSingleOneMemOfSpan
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_2e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureSectionRatiosGenerateFunctions
import Theorems.hex_ee.hex_d0.Thm_GlobalTheory_ZH_WtGen_ratio_res
import Theorems.hex_16.hex_c6.Thm_GlobalTheory_SecRatio_existsUnique_isRatio
import Theorems.hex_e1.hex_d0.Thm_GlobalTheory_TorsLift_points_lift
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_ZH_FibPre_H_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WtGen
open GlobalTheory.ZH.WtPart
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.WtGen
theorem _root_.solution [IsAlgClosed k] {α : Φ.E.X} {φ₀ : (Φ.H 1).Sec} (hφ₀ : Φ.Pure 0 φ₀)
    {V W : Φ.E.B.left.Opens} (hV : Φ.D.q.left ⁻¹ᵁ V ≤ Out.nonzeroLocus φ₀) (hW : IsAffineOpen W)
    (hWV : W ≤ V) (l : Φ.N₀.ι) (h : W ≤ Φ.N₀.U l)
    (hx : ∀ x : Φ.Pt, ∃ φ : (Φ.H 1).Sec, Φ.Pure α φ ∧ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ)
    (S : Subring Γ(Φ.G.left, Φ.D.q.left ⁻¹ᵁ W))
    (hS : ∀ (φ : (Φ.H 1).Sec) r, Φ.Pure α φ → IsRatio φ φ₀ (Φ.D.q.left ⁻¹ᵁ V) r →
      resG _ (Φ.D.q.left.preimage_mono hWV) r ∈ S) :
    Ideal.span {a : Γ(Φ.E.B.left, W) | (Φ.D.q.left.app W).hom a *
      mono Φ.D (Φ.ch l) W (h.trans (Φ.le l)) (Multiplicative.ofAdd α) ∈ S} = ⊤ := by
  rw [← hW.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun a => Φ.E.B.left.basicOpen_le _) ?_
  set U : Φ.E.B.left.Opens := ⨆ a : {a : Γ(Φ.E.B.left, W) | (Φ.D.q.left.app W).hom a *
      mono Φ.D (Φ.ch l) W (h.trans (Φ.le l)) (Multiplicative.ofAdd α) ∈ S},
      Φ.E.B.left.basicOpen (a : Γ(Φ.E.B.left, W)) with hU
  by_contra hn
  have := Φ.E.isAbelian.proper
  have : JacobsonSpace Φ.E.B.left := LocallyOfFiniteType.jacobsonSpace Φ.E.B.hom
  have hne : ((W : Set Φ.E.B.left) ∩ (U : Set Φ.E.B.left)ᶜ).Nonempty := by
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 hn
    exact ⟨y, hy, hy'⟩
  obtain ⟨b, ⟨hbW, hbU⟩, hb⟩ := nonempty_inter_closedPoints hne
    (W.isOpen.isLocallyClosed.inter U.isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨x, hxb⟩ := (GlobalTheory.TorsLift.points_lift k Φ.E Φ.G Φ.D 1 le_rfl).1
    (Over.homMk (pointOfClosedPoint Φ.E.B.hom b hb) (pointOfClosedPoint_comp Φ.E.B.hom b hb))
  obtain ⟨φ, hφ, hxφ⟩ := hx x
  obtain ⟨r, hr, -⟩ := GlobalTheory.SecRatio.existsUnique_isRatio (Φ.H_isLB 1) φ φ₀ _ hV
  obtain ⟨a, ha, ha'⟩ := ratio_res Φ hφ hφ₀ hV hW hWV l h hr
  let p : Sp k := IsLocalRing.closedPoint k
  have hq : Φ.D.q.left (x.left p) = b :=
    (Scheme.Hom.comp_apply x.left Φ.D.q.left p).symm.trans
      ((congrArg (fun z => z.left p) hxb).trans (pointOfClosedPoint_apply Φ.E.B.hom b hb p))
  have h1 : x.left p ∈ Φ.D.q.left ⁻¹ᵁ Φ.E.B.left.basicOpen a :=
    ha' ⟨show Φ.D.q.left (x.left p) ∈ W from hq ▸ hbW, hxφ (show p ∈ ⊤ from trivial)⟩
  have h2 : b ∈ Φ.E.B.left.basicOpen a := hq ▸ h1
  exact hbU (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨a, show _ ∈ S from ha ▸ hS φ r hφ hr⟩, h2⟩)
end GlobalTheory.ZH.WtGen
