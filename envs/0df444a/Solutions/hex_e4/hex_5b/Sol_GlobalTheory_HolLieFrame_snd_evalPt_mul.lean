-- Prove2me | solution 1 for GlobalTheory.HolLieFrame.snd_evalPt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:22:41.958018+00:00
-- url     : https://prove2.me/submissions/68ec5a02-9aa5-4336-8970-f973ee6893d4

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_40.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_InversionStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HolDifferentiableAt
import Definitions.hex_3a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHolomorphicLieFrame
import Theorems.hex_79.hex_12.Thm_GlobalTheory_GrpTangent_epsScale_one
import Theorems.hex_b9.hex_ea.Thm_GlobalTheory_GrpTangent_epsScale_zero_comp
import Theorems.hex_98.hex_07.Thm_GlobalTheory_GrpTangent_sqZeroMap_comp_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Filter Topology GlobalTheory.TangentOrigin
open GlobalTheory GlobalTheory.HolLieFrame
open GlobalTheory.GrpTangent
variable {G : Over (Sp ℂ)} [GrpObj G] {X : Scheme.{0}} {ψ : G.left ⟶ X} {g : ℕ} {e : (Fin g → ℂ) → (Sp ℂ ⟶ X)}
namespace GlobalTheory.HolLieFrame
theorem _root_.solution {v w : epsR ℂ ⟶ G} (hv : IsTangent v) (hw : IsTangent w) (U : X.Opens) (f : Γ(X, U))
    (h : ⊤ ≤ ((v * w).left ≫ ψ) ⁻¹ᵁ U) (h₁ : ⊤ ≤ (v.left ≫ ψ) ⁻¹ᵁ U) (h₂ : ⊤ ≤ (w.left ≫ ψ) ⁻¹ᵁ U) :
    (evalPt (R := DualNumber ℂ) ((v * w).left ≫ ψ) U h f).snd =
      (evalPt (R := DualNumber ℂ) (v.left ≫ ψ) U h₁ f).snd + (evalPt (R := DualNumber ℂ) (w.left ≫ ψ) U h₂ f).snd := by
  let i₁ := LinearMap.inl ℂ ℂ ℂ
  let i₂ := LinearMap.inr ℂ ℂ ℂ
  let p := (sqZeroMap i₁ ≫ v) * (sqZeroMap i₂ ≫ w)
  have hp : ∀ l : ℂ × ℂ →ₗ[ℂ] ℂ, sqZeroMap l ≫ p = (epsScale (l (1, 0)) ≫ v) * (epsScale (l (0, 1)) ≫ w) := by
    intro l
    simp only [p, comp_mul, ← Category.assoc, sqZeroMap_comp_eq]
    rfl
  have e₁ : sqZeroMap (LinearMap.fst ℂ ℂ ℂ) ≫ p = v := by
    rw [hp]; simp [epsScale_one, epsScale_zero_comp hw]
  have e₂ : sqZeroMap (LinearMap.snd ℂ ℂ ℂ) ≫ p = w := by
    rw [hp]; simp [epsScale_one, epsScale_zero_comp hv]
  have e₃ : sqZeroMap (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) ≫ p = v * w := by
    rw [hp]; simp [epsScale_one]
  have hs : Function.Surjective (spMap (TrivSqZeroExt.map (LinearMap.fst ℂ ℂ ℂ)).toRingHom) := by
    refine (PrimeSpectrum.isHomeomorph_comap (TrivSqZeroExt.map (LinearMap.fst ℂ ℂ ℂ)).toRingHom
        (fun x => ⟨1, one_pos, TrivSqZeroExt.map i₁ x, by ext <;> simp [i₁]⟩) fun d hd => ?_).surjective
    have h : d.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hd
    exact ⟨2, by ext1 <;> simp [pow_two, h]⟩
  have hU : ⊤ ≤ (p.left ≫ ψ) ⁻¹ᵁ U := by
    intro q _
    obtain ⟨q, rfl⟩ := hs q
    rw [← e₁] at h₁
    exact h₁ (Set.mem_univ q)
  have key : ∀ (l : ℂ × ℂ →ₗ[ℂ] ℂ) (x : epsR ℂ ⟶ G) (hx : ⊤ ≤ (x.left ≫ ψ) ⁻¹ᵁ U), sqZeroMap l ≫ p = x →
      (evalPt (R := DualNumber ℂ) (x.left ≫ ψ) U hx f).snd =
        l (evalPt (R := TrivSqZeroExt ℂ (ℂ × ℂ)) (p.left ≫ ψ) U hU f).snd := by
    rintro l _ hx rfl
    have := evalPt_spMap_comp (TrivSqZeroExt.map l).toRingHom (p.left ≫ ψ) U hU hx f
    exact (congrArg TrivSqZeroExt.snd this).trans (TrivSqZeroExt.snd_map _ _)
  rw [key _ _ _ e₁, key _ _ _ e₂, key _ _ _ e₃]
  rfl
end GlobalTheory.HolLieFrame
