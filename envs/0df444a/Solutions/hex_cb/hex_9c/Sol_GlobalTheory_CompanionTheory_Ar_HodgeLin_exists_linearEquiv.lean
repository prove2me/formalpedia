-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeLin.exists_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:49.055158+00:00
-- url     : https://prove2.me/submissions/61852f3d-b280-4b00-96ee-bd56410f02e8

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_36.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnif
import Theorems.hex_10.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLin_isTangent_iff
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_7e.hex_7d.Thm_GlobalTheory_UnifDifferential_isDiff_mul
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_UnifDifferential_isDiff_scale
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLin
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Spec (CommRingCat.of ℂ) ⟶ X}
  {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ G.left}
namespace GlobalTheory.CompanionTheory.Ar.HodgeLin
theorem _root_.solution : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] (z : Spec (CommRingCat.of ℂ) ⟶ X) (V : Type)
    [AddCommGroup V] [Module ℂ V] (M : LieModel G z V) (A : Over (Sp ℂ)) [GrpObj A] (φ : A.left ⟶ G.left) (L : LB A.left)
    (g : ℕ) (u : HolUnif A L g), IsGrpPullback A G z φ → (∀ v, IsTangent v → ∃! w, u.IsDiff w v) →
    (∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) →
    ∃ D : V ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, ∃ x : epsR ℂ ⟶ A, IsTangent x ∧ x.left ≫ φ = (M.pt v).left ∧ u.IsDiff (D v) x := by
  intro X G _ z V _ _ M A _ φ L g u hp h1 h2
  let Φ := tanEquiv hp
  let x : V → (epsR ℂ ⟶ A) := fun v => Φ.symm (M.pt v)
  have hΦx : ∀ v, Φ (x v) = M.pt v := fun v => Φ.apply_symm_apply _
  have hleft : ∀ v, (x v).left ≫ φ = (M.pt v).left := fun v => congrArg (fun q => q.left) (hΦx v)
  have tx : ∀ v, IsTangent (x v) := fun v => (isTangent_iff hp _).2 (by
    change IsTanAt G z (Φ (x v))
    rw [hΦx]
    exact M.tan v)
  have xadd : ∀ v v', x (v + v') = x v * x v' := fun v v' => by
    simp only [x]
    rw [M.add, map_mul]
  have xsmul : ∀ (c : ℂ) v, x (c • v) = Chart.spMap (Chart.scaleD c) ≫ x v := fun c v => by
    apply Φ.injective
    rw [hΦx]
    apply Over.OverMorphism.ext
    rw [M.smul c v, ← hleft v]
    exact (Category.assoc _ _ _).symm
  have tan' : ∀ {y : epsR ℂ ⟶ A}, IsTangent y → Chart.IsTan y := fun h => (Chart.isTan_iff _).2 h
  choose d hd hu using fun v => h1 (x v) (tx v)
  let Dl : V →ₗ[ℂ] (Fin g → ℂ) :=
    { toFun := d
      map_add' := fun v v' => by
        symm
        apply hu
        rw [xadd]
        exact UnifDifferential.isDiff_mul u (tan' (tx v)) (tan' (tx v')) (hd v) (hd v')
      map_smul' := fun c v => by
        symm
        apply hu
        rw [xsmul]
        exact UnifDifferential.isDiff_scale u (hd v) c }
  have inj : Function.Injective Dl := fun v v' e => by
    have e' : d v = d v' := e
    have h : x v = x v' := (h2 (d v')).unique ⟨tx v, e' ▸ hd v⟩ ⟨tx v', hd v'⟩
    exact M.inj (by rw [← hΦx, ← hΦx, h])
  have surj : Function.Surjective Dl := fun w => by
    obtain ⟨y, ⟨ty, dy⟩, -⟩ := h2 w
    obtain ⟨v, hv⟩ := M.onto _ ((isTangent_iff hp y).1 ty)
    have hy : x v = y := Φ.injective (by rw [hΦx]; exact hv)
    exact ⟨v, (hu v w (hy ▸ dy)).symm⟩
  exact ⟨LinearEquiv.ofBijective Dl ⟨inj, surj⟩, fun v => ⟨x v, tx v, hleft v, hd v⟩⟩
end GlobalTheory.CompanionTheory.Ar.HodgeLin
