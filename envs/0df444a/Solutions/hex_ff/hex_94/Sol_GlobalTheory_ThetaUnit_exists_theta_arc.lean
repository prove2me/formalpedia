-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_theta_arc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:51.534754+00:00
-- url     : https://prove2.me/submissions/b5da9398-5555-47d0-aa4e-16a7a5b6979b

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_d4.hex_2a.Thm_GlobalTheory_ThetaUnit_exists_pull_secOn
import Theorems.hex_97.hex_6f.Thm_GlobalTheory_ThetaUnit_IsPushGen_exists_mem_basicOpen
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_25.hex_33.Thm_GlobalTheory_ThetaUnit_exists_theta
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution (hG : GlobalFnsSt) (hS : SecBaseChangeSt) {Y : Model Xo c β} {O' : Type} [CommRing O']
    [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R) {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X}
    (W : ArcWit Y a I f u χ) (th : W.P.D.toPre.SecB 1 0)
    (hth : ∃ x, W.P.D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus th) :
    ∃ (σ : H0 W.P.U.LG.L 1) (fam : ∀ α, W.P.D.toPre.SecB 1 α), fam 0 = th ∧
      (∀ n, W.P.U.toUnifPre.ExpandsAt n 1 σ fam) ∧
      (∀ α, α ≠ 0 → ∃ r ∈ I, ∃ g : W.P.D.toPre.SecB 1 α,
        SecIsMul W.P.D.toPre.P.A.hom r (fam α) g) ∧
      (∀ (σ' : H0 W.P.U.LG.L 1) (fam' : ∀ α, W.P.D.toPre.SecB 1 α), fam' 0 = th →
        (∀ n, W.P.U.toUnifPre.ExpandsAt n 1 σ' fam') → σ' = σ) ∧
      (∀ s : H0 W.P.U.LG.L 1, ∃! r : R, SecIsMul W.t.G.hom r s σ) ∧
      (∀ (s : H0 W.P.U.LG.L 1) (r : R), SecIsMul W.t.G.hom r s σ →
        (IsUnit r ↔ NonzeroOnSpecial W.P.U s)) ∧
      (∃ w₂, IsRigIso W.m.cm W.P.U.LG Y.t.PP w₂) ∧
      ∀ w₂ : LB.Iso W.P.U.LG.L (Y.t.PP.L.pull W.m.φ), w₂.IsGen →
        (∀ (V : Y.X.Opens) (s : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j)), ⊤ ≤ χ ⁻¹ᵁ V →
          s ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ V) →
          (∃! r : R, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ) ∧
          ∀ r : R, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ →
            (IsUnit r ↔ ∃ g j, Y.t.G.hom g = χ (closedPoint R) ∧
              g ∈ Y.t.G.left.basicOpen (s j))) ∧
        (PushInvertible Y.t.G Y.t.PP.L → (∃ V θ, ⊤ ≤ χ ⁻¹ᵁ V ∧ IsPushGen Y.t.G Y.t.PP.L V θ) ∧
          ∀ V θ, ⊤ ≤ χ ⁻¹ᵁ V → IsPushGen Y.t.G Y.t.PP.L V θ →
            ∃ r : Rˣ, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) θ r.val σ) := by
  have := W.t.semi.geomConnected
  obtain ⟨σ, fam, h₀, h₁, h₂, h₃, h₄, h₅⟩ := exists_theta hG hS hI W.P.U th hth
  refine ⟨σ, fam, h₀, h₁, h₂, h₃, h₄, fun s r h => (h₅ s r h).1, ?_, fun w₂ hw₂ => ?_⟩
  · rw [W.P.bundle]
    obtain ⟨w₂, h, h', -⟩ := W.m.lin
    exact ⟨w₂, h, h'⟩
  have main : ∀ (V : Y.X.Opens) (s : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j)), ⊤ ≤ χ ⁻¹ᵁ V →
      s ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ V) →
      (∃! r : R, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ) ∧
      ∀ r : R, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ →
        (IsUnit r ↔ ∃ g j, Y.t.G.hom g = χ (closedPoint R) ∧ g ∈ Y.t.G.left.basicOpen (s j)) := fun V s hV hs => by
    obtain ⟨s', hz, hp⟩ := exists_pull_secOn hw₂ Y.t.PP.isLB W.P.U.LG.isLB (V := Y.t.G.hom ⁻¹ᵁ V)
      (fun y => (congrArg (fun q => q y ∈ V) W.m.cart.1.w).mpr (hV (x := W.t.G.hom y) trivial)) hs
    refine ⟨by simpa only [hp] using h₄ s', fun r hr => (h₅ s' r ((hp _ _ _ _).1 hr)).2.trans
      ⟨fun ⟨g, hg, hn⟩ => ?_, fun ⟨g, j, hg, hn⟩ => ?_⟩⟩
    · obtain ⟨j, hj⟩ := (hz g).1 hn
      exact ⟨_, j, (congrArg (fun q => q g) W.m.cart.1.w).trans (congrArg χ hg), hj⟩
    · obtain ⟨g', rfl, hg'⟩ := Scheme.exists_preimage_of_isPullback W.m.cart.1 g (closedPoint R) hg
      exact ⟨g', hg', (hz g').2 ⟨j, hn⟩⟩
  refine ⟨main, fun hP => ⟨?_, fun V θ hV hθ => ?_⟩⟩
  · obtain ⟨V, hV, θ, hθ, hg, -⟩ := hP (χ (closedPoint R))
    exact ⟨V, θ, (Scheme.preimage_eq_top_of_closedPoint_mem χ hV).ge, hθ, hg⟩
  · obtain ⟨⟨r, hr, -⟩, hu⟩ := main V θ hV hθ.1
    obtain ⟨v, rfl⟩ := (hu r hr).2 (hθ.exists_mem_basicOpen hP (hV (x := closedPoint R) trivial))
    exact ⟨v, hr⟩
end GlobalTheory.ThetaUnit
