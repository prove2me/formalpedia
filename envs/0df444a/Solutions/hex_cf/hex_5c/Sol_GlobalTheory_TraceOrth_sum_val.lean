-- Prove2me | solution 1 for GlobalTheory.TraceOrth.sum_val
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:35:37.974596+00:00
-- url     : https://prove2.me/submissions/8229a516-ef7f-4d85-bffe-eec3e3ce3ba2

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_ThetaTrace_act_val
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_a5.hex_1c.Thm_GlobalTheory_ThetaTrace_mem_transKer_mulT
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ThetaTrace_sv_smul
import Theorems.hex_c7.hex_bd.Thm_GlobalTheory_TraceOrth_cf_comp
import Theorems.hex_b7.hex_57.Thm_GlobalTheory_TraceOrth_cf_transl
import Theorems.hex_30.hex_06.Thm_GlobalTheory_TraceOrth_char_sum
import Theorems.hex_c9.hex_9b.Thm_GlobalTheory_TraceOrth_cu_transl
import Theorems.hex_c3.hex_b4.Thm_GlobalTheory_TraceOrth_exists_root
import Theorems.hex_30.hex_08.Thm_GlobalTheory_TraceOrth_gs_cf
import Theorems.hex_ec.hex_5a.Thm_GlobalTheory_TraceOrth_transl_transl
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
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {Y : Scheme.{0}} {x x' : Y ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk x' ⊗ A).left ⟶ (Over.mk x ⊗ A).left}
variable {p : ℕ} {β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))}
  {β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2))}
  {Ψ₄ : (Over.mk x' ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {k : ℤ} {β₄ : LB.Gen (isoLB A L Ψ₄ k)}
theorem solution [IsDomain Γ(Y, ⊤)] [IsCommMonObj A] (hA : IsAbelianScheme A) (h0 : IsPointed A Ψ)
    (h' : IsPointed A Ψ') (hc : Ψ' ≫ Ψ = Ψ₄)
    (hβ : β.IsGen) (hβ₀ : β₀.IsGen) {β₂ : LB.Gen (isoLB A L (Ψ' ≫ (mulT A (Over.mk x) p).left) k)}
    (h₂ : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x' ⊗ A).left) (z : Z) (J), Good L.L z J →
      val β₂ r z J = val β₄ r z J * gam β β₀ (r ≫ Ψ') z J)
    {D : Type} [Group D] [Fintype D] (e : D →* (Over.mk x ⟶ A)) (he : ∀ d, e d ^ p = 1)
    (U : D → ThetaGrp A L.L k (Over.mk x')) (hU : ∀ d, IsDescLift A L _ k β₂ (U d))
    (hUe : ∀ d, (translT A (U d).pt).left ≫ Ψ' = Ψ' ≫ (translT A (e d)).left)
    {n : ℕ} {c : Fin n → (Over.mk x ⟶ A)} (hr : IsRepsModTors (transKer A Ψ) p c)
    (hnt : ∀ i, c i ^ p ≠ 1 → ∃ d, ¬ WeilIs A L.L ((p : ℤ) ^ 2) (e d) (c i) 1)
    {s : LB.Sec (LPow A L.L 1 (Over.mk x))} {s₁ : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x))}
    {s₀ s' : LB.Sec (LPow A L.L 1 (Over.mk x'))} {s₄ : LB.Sec (LPow A L.L k (Over.mk x'))}
    (hs₁ : IsCarried A L _ _ β₀ s s₁) (hs₄ : IsCarried A L Ψ₄ k β₄ s₀ s₄) {a : Γ(Y, ⊤)}
    (ha : ∀ j, s'.f j = liftFun A (T := Over.mk x') _ a * s₀.f j)
    (htr : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) (J), Good L.L z J →
      sv A L s' (r ≫ Ψ) z J = ∑ i, ((val β (r ≫ (translT A (c i)).left) z J)⁻¹).val *
        sv A L s₁ (r ≫ (translT A (c i)).left) z J)
    (F : D → LB.Sec (LPow A L.L k (Over.mk x'))) (hF : ∀ d, IsActOf A L.L k (U d) s₄ (F d)) :
    ∃ ζ : Γ(Y, ⊤)ˣ, ζ ^ p = 1 ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x' ⊗ A).left) (z : Z) (J), Good L.L z J →
        cf r z a * ∑ d, sv A L (F d) r z J = cf r z ((Fintype.card D : Γ(Y, ⊤)) * ζ.val) *
          (sv A L s (r ≫ Ψ' ≫ (mulT A (Over.mk x) p).left) z J * (val β₂ r z J).val) := by
  subst hc
  obtain ⟨i₀, hi₀, hu⟩ := hr.2 1 (Subgroup.one_mem _)
  have hi₀' : c i₀ ^ p = 1 := by simpa using hi₀
  obtain ⟨ζ, hζ, hζv⟩ := exists_root hA hβ hβ₀ hi₀' (hr.1 i₀)
  refine ⟨ζ, hζ, fun Z r z J hJ => ?_⟩
  have term : ∀ d, cf r z a * sv A L (F d) r z J = ∑ i,
      (gam β β₀ ((r ≫ Ψ') ≫ (translT A (e d * c i)).left) z J *
        (gam β β₀ ((r ≫ Ψ') ≫ (translT A (e d)).left) z J)⁻¹).val *
      (sv A L s ((r ≫ Ψ') ≫ (translT A (c i)).left ≫ (mulT A (Over.mk x) p).left) z J * (val β₂ r z J).val) := by
    intro d
    have q : (r ≫ (translT A (U d).pt).left) ≫ Ψ' = (r ≫ Ψ') ≫ (translT A (e d)).left := by
      rw [Category.assoc, hUe, Category.assoc]
    have a₁ := sv_smul (T := Over.mk x') ha ((r ≫ (translT A (U d).pt).left) ≫ Ψ' ≫ Ψ) z hJ
    have a₂ : gs (((r ≫ (translT A (U d).pt).left) ≫ Ψ' ≫ Ψ) ≫ (fst (Over.mk x') A).left) z ⊤ a = cf r z a := by
      rw [gs_cf, ← Category.assoc, cf_comp h0.1, cf_comp h'.1, cf_transl]
    have a₃ := htr Z ((r ≫ (translT A (U d).pt).left) ≫ Ψ') z J hJ
    rw [Category.assoc _ Ψ' Ψ, a₁, a₂, q] at a₃
    rw [act_val (hF d) r z hJ, (hU d).val r z hJ, hs₄.val _ z hJ, h₂ _ (r ≫ _) z J hJ, q]
    refine Eq.trans (b := (val β₂ r z J).val * ((gam β β₀ ((r ≫ Ψ') ≫ (translT A (e d)).left) z J)⁻¹).val *
      (cf r z a * sv A L s₀ ((r ≫ (translT A (U d).pt).left) ≫ Ψ' ≫ Ψ) z J)) ?_ ?_
    · rw [mul_inv, Units.val_mul, Units.val_mul]
      linear_combination (cf r z a * (val β₂ r z J).val *
        ((gam β β₀ ((r ≫ Ψ') ≫ (translT A (e d)).left) z J)⁻¹).val *
        sv A L s₀ ((r ≫ (translT A (U d).pt).left) ≫ Ψ' ≫ Ψ) z J) *
          (val β₄ (r ≫ (translT A (U d).pt).left) z J).inv_mul
    · rw [a₃, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have m : (translT A (e d * c i)).left ≫ (mulT A (Over.mk x) p).left =
          (translT A (c i)).left ≫ (mulT A (Over.mk x) p).left := by
        rw [← transl_transl, Category.assoc, mem_transKer.1 ((mem_transKer_mulT p _).2 (he d))]
      rw [hs₁.val _ z hJ, Category.assoc _ (translT A (e d)).left, transl_transl, mul_comm (c i),
        Category.assoc _ (translT A (e d * c i)).left, m, Units.val_mul,
        gam.eq_1 β β₀ ((r ≫ Ψ') ≫ (translT A (e d * c i)).left), Units.val_mul]
      ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun d _ => term d, Finset.sum_comm, Finset.sum_eq_single i₀]
  · rw [← Finset.sum_mul, mem_transKer.1 ((mem_transKer_mulT p _).2 hi₀'), Category.assoc]
    congr 1
    rw [map_mul, map_natCast, ← cf_comp h'.1 r z, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_comm (e d), ← transl_transl, ← Category.assoc, hζv _ _ z J hJ,
      mul_inv_cancel_right, cu_transl]
    rfl
  · intro i _ hi
    rw [← Finset.sum_mul, char_sum hA hβ hβ₀ e he (hr.1 i)
      (hnt i fun h => hi (hu i (by simpa using h))) _ z hJ, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
