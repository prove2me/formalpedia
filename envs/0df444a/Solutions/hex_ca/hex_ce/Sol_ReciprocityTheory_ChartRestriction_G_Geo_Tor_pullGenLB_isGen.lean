-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.pullGenLB_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:45.853524+00:00
-- url     : https://prove2.me/submissions/1307f8f0-6808-4585-a7cb-a4717b7e423a

import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
private theorem res_res_lemma {X : Scheme.{0}} {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V)
    (x : Γ(X, U)ˣ) : res h2 (res h1 x) = res (h2.trans h1) x := by
  ext
  change (X.presheaf.map (homOfLE h1).op ≫ X.presheaf.map (homOfLE h2).op).hom (x : Γ(X, U)) = _
  rw [← Functor.map_comp]
  rfl
private theorem pullU_res_lemma_2 {X Y : Scheme.{0}} (f : Y ⟶ X) {U V : X.Opens} (h : V ≤ U)
    (x : Γ(X, U)ˣ) : pullU f V (res h x) = res ((TopologicalSpace.Opens.map f.base).monotone h : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U) (pullU f U x) := by
  ext
  change (X.presheaf.map (homOfLE h).op ≫ f.app V).hom (x : Γ(X, U)) =
    (f.app U ≫ Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map f.base).monotone h : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U)).op).hom (x : Γ(X, U))
  rw [f.naturality]
  rfl
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} {c : LB.Gen L} (hc : c.IsGen) (h : Y ⟶ X) :
    (pullGenLB c h).IsGen := by
  unfold LB.Gen.IsGen at hc ⊢
  rintro (j : PUnit → L.ι) (j' : PUnit → L.ι)
  have key : ∀ (a : Γ(X, L.U (j PUnit.unit))ˣ) (b : Γ(X, L.U (j' PUnit.unit))ˣ),
      res (inf_le_left : L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit) ≤ L.U (j PUnit.unit)) a =
        L.g (j PUnit.unit) (j' PUnit.unit) *
          res (inf_le_right : L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit) ≤ L.U (j' PUnit.unit)) b →
      res (inf_le_left : LB.wchart L (fun _ : PUnit => h) j ⊓ LB.wchart L (fun _ : PUnit => h) j' ≤ LB.wchart L (fun _ : PUnit => h) j)
          (res (LB.wchart_le L (fun _ : PUnit => h) j PUnit.unit : LB.wchart L (fun _ : PUnit => h) j ≤ h ⁻¹ᵁ L.U (j PUnit.unit))
            (pullU h (L.U (j PUnit.unit)) a)) =
        (∏ k : PUnit, (res (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ : PUnit => h) j k))
            (inf_le_right.trans (LB.wchart_le L (fun _ : PUnit => h) j' k)) :
              LB.wchart L (fun _ : PUnit => h) j ⊓ LB.wchart L (fun _ : PUnit => h) j' ≤ h ⁻¹ᵁ (L.U (j k) ⊓ L.U (j' k)))
            (pullU h (L.U (j k) ⊓ L.U (j' k)) (L.g (j k) (j' k)))) ^ (1 : ℤ)) *
        res (inf_le_right : LB.wchart L (fun _ : PUnit => h) j ⊓ LB.wchart L (fun _ : PUnit => h) j' ≤ LB.wchart L (fun _ : PUnit => h) j')
          (res (LB.wchart_le L (fun _ : PUnit => h) j' PUnit.unit : LB.wchart L (fun _ : PUnit => h) j' ≤ h ⁻¹ᵁ L.U (j' PUnit.unit))
            (pullU h (L.U (j' PUnit.unit)) b)) := by
    intro a b e
    have hW : LB.wchart L (fun _ : PUnit => h) j ⊓ LB.wchart L (fun _ : PUnit => h) j' ≤ h ⁻¹ᵁ (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit)) :=
      fun _ hx => ⟨LB.wchart_le L (fun _ : PUnit => h) j PUnit.unit hx.1,
        LB.wchart_le L (fun _ : PUnit => h) j' PUnit.unit hx.2⟩
    have e' := congrArg (fun x => res hW (pullU h (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit)) x)) e
    simp only [map_mul, pullU_res_lemma_2, res_res_lemma] at e'
    simp only [res_res_lemma, Fintype.prod_unique, zpow_one]
    exact e'
  exact key _ _ (hc (j PUnit.unit) (j' PUnit.unit))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
