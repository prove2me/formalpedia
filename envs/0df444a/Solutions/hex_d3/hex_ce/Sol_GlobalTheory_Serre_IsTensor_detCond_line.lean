-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.detCond_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:52.579221+00:00
-- url     : https://prove2.me/submissions/0b810328-ed7d-456a-922c-f0616df6cdb4

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_8e.hex_c0.Thm_GlobalTheory_Serre_Lie_lieMult_of_isLieBasis
import Theorems.hex_b3.hex_35.Thm_GlobalTheory_Serre_IsTensor_detCond
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_Serre_ringOfIntegers_injective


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open GlobalTheory.GrpTangent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {k : Type} [Field k] {O O' : Type} [CommRing O] [CommRing O']
open GlobalTheory.Serre.IsTensor
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H]
open NumberField
variable [CharZero k] {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  {a : OAct (𝓞 K) G} {b : OAct (𝓞 K) H}
variable {M : Type} [AddCommGroup M] [Module (𝓞 K) M] [Module (𝓞 E) M]
  [IsScalarTower (𝓞 K) (𝓞 E) M] [Module.Finite (𝓞 E) M] [Module.Projective (𝓞 E) M]
  (h : IsTensor H b G a M)
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution {G₁ H₁ : Over (Sp k)} [GrpObj G₁] [GrpObj H₁] [IsCommMonObj G₁]
    [IsCommMonObj H₁] {a₁ : OAct (𝓞 K) G₁} {b₁ : OAct (𝓞 K) H₁} (h : IsTensor H₁ b₁ G₁ a₁ M)
    [IsCMField E] {X : Host E} (D : Datum X) (r : 𝓞 K) (hr : algebraMap (𝓞 K) (𝓞 E) r = X.rt)
    (hK : Algebra.adjoin ℚ {(r : K)} = ⊤) {τ₀ : 𝓞 K →+* k} {v : epsR k ⟶ G₁} (hv : IsLieBasis ![v])
    (hτ : ∀ x, (v ≫ a₁.act x).left = spMap (epsScaleR (τ₀ x)) ≫ v.left)
    (hp : D.p = Module.finrank (𝓞 E) M) (hq : D.q = 0) :
    DetCond D (h.algAct (𝓞 E)) (𝟙 _) (τ₀ r) := by
  have H := Lie.lieMult_of_isLieBasis a₁ hv (τ₀ := τ₀) fun i ↦ by
    rw [Subsingleton.elim i 0]; exact hτ
  refine h.detCond D _ _ r hr (p₀ := 1) (q₀ := 0) (fun σ ↦ ⟨fun e ↦ ?_, fun e ↦ H.2 σ ?_⟩)
    (by rw [hp, _root_.one_mul]) (by rw [hq, zero_mul])
  · let l (σ : 𝓞 K →+* k) : K →ₐ[ℚ] k :=
      (IsFractionRing.lift (ringOfIntegers_injective k K σ)).toRatAlgHom
    have hl : ∀ σ (x : 𝓞 K), l σ x = σ x := fun σ x ↦
      IsFractionRing.lift_algebraMap (ringOfIntegers_injective k K σ) x
    have : l σ = l τ₀ := AlgHom.ext_of_adjoin_eq_top hK fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, hl, hl, e]
    obtain rfl : σ = τ₀ := RingHom.ext fun x ↦ by rw [← hl, this, hl]
    exact H.1
  · rintro rfl
    exact e rfl
end GlobalTheory.Serre.IsTensor
