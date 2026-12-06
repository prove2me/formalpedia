-- Prove2me | solution 1 for GlobalTheory.ThetaTraceBC.isThetaTrace_iff_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:16:59.838479+00:00
-- url     : https://prove2.me/submissions/cd9552be-d38f-4e83-918f-32dbbcb8f137

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_ed.hex_65.Thm_GlobalTheory_ThetaTrace_IsMulPull_unique
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_ThetaTrace_IsRigIso_val_unique
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_ThetaTrace_act_val
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ThetaTrace_exists_isActOf
import Theorems.hex_7e.hex_fd.Thm_GlobalTheory_ThetaTrace_exists_isCarried
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_ThetaTrace_exists_isDescLift
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
import Theorems.hex_d9.hex_17.Thm_GlobalTheory_ThetaTraceBC_isMulPull_pull
import Theorems.hex_32.hex_da.Thm_GlobalTheory_ThetaTraceBC_isPullback_whisk
import Theorems.hex_b2.hex_6e.Thm_GlobalTheory_ThetaTraceBC_isRigIso_pull
import Theorems.hex_26.hex_74.Thm_GlobalTheory_ThetaTraceBC_mem_transKer_pull
import Theorems.hex_21.hex_9f.Thm_GlobalTheory_ThetaTraceBC_reps_iff
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_ThetaTraceBC_sum_of_sv_flat
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_ThetaTraceBC_sv_of_pullRel
import Theorems.hex_0e.hex_de.Thm_GlobalTheory_ThetaTraceBC_transl_whisk_left
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}
theorem solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) [Flat σ.left] [Surjective σ.left]
    (hσ : (σ'.left : Y' ⟶ Y) = σ.left) (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left)
    (hrat : ∀ c' ∈ transKer A Ψ', ∃ c : Over.mk x ⟶ A, σ ≫ c = c') {p : ℕ}
    {s : LB.Sec (LPow A L.L 1 (Over.mk x))} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
    {u : LB.Sec (LPow A L.L 1 (Over.mk w))} {u' : LB.Sec (LPow A L.L 1 (Over.mk w'))}
    (hu : PullRel L.L 1 (σ ▷ A) s u) (hu' : PullRel L.L 1 (σ' ▷ A) s' u')
    (hβ : ∃ β, IsRigIso A L Ψ ((p : ℤ) ^ 2) β) (hs : ∃ s₁, IsMulPull A L p s s₁) :
    IsThetaTrace A L Ψ p s s' ↔ IsThetaTrace A L Ψ' p u u' := by
  have : Flat (σ ▷ A).left := MorphismProperty.of_isPullback (P := @Flat) (isPullback_whisk σ).flip inferInstance
  have : Surjective (σ ▷ A).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_whisk σ).flip inferInstance
  have := Flat.epi_of_flat_of_surjective (σ ▷ A).left
  have := Flat.epi_of_flat_of_surjective σ.left
  have hinj : Function.Injective (precomp (A := A) σ) := fun a b e =>
    Over.OverMorphism.ext ((cancel_epi σ.left).1 (congrArg (·.left) e))
  have hr := fun {n : ℕ} (r : Fin n → (Over.mk x ⟶ A)) =>
    reps_iff (precomp σ) hinj (mem_transKer_pull hΨ h0) hrat p r
  constructor
  · intro h
    obtain ⟨β, s₁, n, c, hβ, hs, hc, hv⟩ := isThetaTrace_iff.1 h
    obtain ⟨β', hβ', vβ⟩ := isRigIso_pull hσ hΨ h0 hβ
    obtain ⟨u₁, hu₁, v₁⟩ := isMulPull_pull σ hu hs
    refine isThetaTrace_iff.2 ⟨β', u₁, n, fun i => σ ≫ c i, hβ', hu₁, (hr c).2 hc, fun Z r z J hJ => ?_⟩
    rw [sv_of_pullRel hu' _ z hJ, Category.assoc, hΨ, ← Category.assoc, hv _ _ z J hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vβ _ z hJ, sv_of_pullRel v₁ _ z hJ, Category.assoc, Category.assoc, transl_whisk_left]
  · intro h
    obtain ⟨β'', u₂, n, c', hβ'', hu₂, hc', hv⟩ := isThetaTrace_iff.1 h
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨s₁, hs⟩ := hs
    obtain ⟨β', hβ', vβ⟩ := isRigIso_pull hσ hΨ h0 hβ
    obtain ⟨u₁, hu₁, v₁⟩ := isMulPull_pull σ hu hs
    obtain rfl := hu₂.unique hG hA hu₁
    choose c hc using fun i => hrat _ (hc'.1 i)
    obtain rfl : c' = fun i => σ ≫ c i := funext fun i => (hc i).symm
    have hc := (hr c).1 hc'
    obtain ⟨t, ht⟩ := exists_isCarried hβ.2.1 s'
    choose U hcU hU using fun i => exists_isDescLift hβ.2.1 (hc.1 i)
    choose F hF using fun i => exists_isActOf (U i) s₁
    obtain rfl : c = fun i => (U i).pt := funext fun i => (hcU i).symm
    refine ⟨β, s₁, t, n, U, F, hβ, hs, ht, hc, hU, hF, sum_of_sv_flat (σ ▷ A).left fun z J hJ => ?_⟩
    have e := hv _ (𝟙 _) z J hJ
    rw [sv_of_pullRel hu' _ z hJ, Category.id_comp, hΨ] at e
    rw [ht.val _ z hJ, e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_val (hF i) _ z hJ, (hU i).val _ z hJ, Units.val_mul, hβ''.val_unique hG hA hβ' _ z hJ, vβ _ z hJ,
      sv_of_pullRel v₁ _ z hJ, Category.id_comp, transl_whisk_left]
    ring
