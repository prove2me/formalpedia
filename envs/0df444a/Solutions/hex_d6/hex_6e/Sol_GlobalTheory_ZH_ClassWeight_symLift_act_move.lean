-- Prove2me | solution 1 for GlobalTheory.ZH.ClassWeight.symLift_act_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:23:15.265779+00:00
-- url     : https://prove2.me/submissions/58786bb5-0fbb-42d8-8c04-0e6f46b7a416

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_77.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricLiftActionGeometricFibre
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_ZH_ClassWeight_secRel_sum
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_ZH_ClassWeight_isActOf_unique
import Theorems.hex_b1.hex_f0.Thm_P2M_GlobalTheory_ZH_ClassWeight_exists_isActOf__1ef81c5f8cd8
import Theorems.hex_70.hex_75.Thm_GlobalTheory_ZH_ClassWeight_ofSec_eq_sum
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_ThetaPtMove_symLift_move
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ClassWeight
open ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.ThetaPtMove
variable {B B' : Scheme.{0}} {G : Over B} [GrpObj G] {A : Over B'} [GrpObj A]
  {f : B' ⟶ B} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over B'} {T₀ : Over B} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left} {w : LB.Iso L₁ (L₀.pull φ)}
namespace GlobalTheory.ZH.ClassWeight
theorem _root_.solution [IsCommMonObj A] (hw : w.IsGen) (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) {k : ℤ} {n : ℕ}
    {x : T ⟶ A} {x₀ : T₀ ⟶ G} (hx : τ ≫ x₀.left = x.left ≫ φ) (hn : x ^ n = 1) {θ₀ : ThetaGrp G L₀ k T₀}
    (H₀ : SymLift G L₀ k n x₀ θ₀) {I : Type} [Fintype I] (c : I → I → Γ(T₀.left, ⊤)) (c' : I → I → Γ(T.left, ⊤))
    (hc : ∀ l i, τ.appTop.hom (c l i) = c' l i)
    {t : I → LB.Sec (LPow A L₁ k T)} {s : I → LB.Sec (LPow G L₀ k T₀)} (h : ∀ l, SecRel hp τ hτ w (t l) (s l))
    (hs : ∀ i σ, IsActOf G L₀ k θ₀ (s i) σ → ∀ j, σ.f j = ∑ l, liftFun G _ (c l i) * (s l).f j) :
    ∃ θ : ThetaGrp A L₁ k T, SymLift A L₁ k n x θ ∧ ∀ i t', IsActOf A L₁ k θ (t i) t' →
      SecM.ofSec A t' = ∑ l, c' l i • SecM.ofSec A (t l) := by
  obtain ⟨θ, hθ, H⟩ := symLift_move hp τ hτ hw hL₀ hL₁ hx hn H₀
  refine ⟨θ, hθ, fun i t' ht' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_isActOf' hL₀ θ₀ (s i)
  have e := ofSec_eq_sum _ _ σ (hs i σ hσ)
  have hr := secRel_sum hp τ hτ (fun l => c l i) h
  rw [← e] at hr
  refine (isActOf_unique hL₁ ht' (H _ _ _ _ (h i) hr hσ)).trans ?_
  simp only [hc]
  rfl
end GlobalTheory.ZH.ClassWeight
