-- Prove2me | solution 1 for GlobalTheory.CM.NumInh.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:47:37.739354+00:00
-- url     : https://prove2.me/submissions/16e50009-a474-487b-bbbc-69dc18abda2f

import Mathlib
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSecGeneric
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Theorems.hex_fb.hex_c5.Thm_GlobalTheory_CM_NumInh_exists_isDiffOf
import Theorems.hex_2a.hex_60.Thm_GlobalTheory_CM_NumInh_dim_pos_of_hasType
import Theorems.hex_6d.hex_ca.Thm_GlobalTheory_CM_NumInh_exists_bound
import Theorems.hex_5b.hex_bd.Thm_GlobalTheory_CM_GenFib_nonempty_of_baseChange
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_CM_LieMetric_exists_unique_isHerm
import Theorems.hex_af.hex_c0.Thm_GlobalTheory_CM_Test_hasType_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.NumInh
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.NumInh
theorem _root_.solution (hU : ThetaUnifAV) (hL : Out.Laws) {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ} (X : CMObj H K ρ σ₁ p q) :
    ∃ (FA : ∀ b, GenFib (X.A b).pol) (FB : GenFib X.B.pol) (hA : ∀ b, HermFam K (Fin (FA b).P₀.g → K))
      (hB : HermFam K (Fin FB.P₀.g → K))
      (M : ∀ j : Fin p ⊕ Fin q, (Fin (FA j.isLeft).P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)) (Λ : ℝ),
      (∀ b, 1 ≤ (FA b).P₀.g ∧ (FA b).IsHerm (hA b)) ∧ FB.IsHerm hB ∧ (∀ j, (FA j.isLeft).IsDiffOf FB (X.φ j) (M j)) ∧
      0 < Λ ∧ ∀ j (τ : E →+* ℂ), ‖τ (X.hh j : E)‖ ≤ Λ ^ 2 := by
  have FA := fun b => (GenFib.nonempty_of_baseChange hL.polBaseChange K (X.A b).pol).some
  obtain ⟨FB⟩ := GenFib.nonempty_of_baseChange hL.polBaseChange K X.B.pol
  choose hA hA' using fun b => (LieMetric.exists_unique_isHerm hU hL K _ (FA b)).1
  obtain ⟨hB, hB'⟩ := (LieMetric.exists_unique_isHerm hU hL K _ FB).1
  choose M hM using fun j : Fin p ⊕ Fin q =>
    @exists_isDiffOf K _ _ _ (FA j.isLeft) FB (X.φ j) (X.lin j).isMonHom
  obtain ⟨Λ, h₁, h₂⟩ := exists_bound X.hh
  refine ⟨FA, FB, hA, hB, M, Λ, fun b => ⟨(FA b).fib.1 ▸ ?_, hA' b⟩, hB', hM, h₁, h₂⟩
  cases b
  · exact dim_pos_of_hasType X.split (by rw [neg_sq, X.ρ_sq]) _ (Test.hasType_neg X.ρ_sq X.typeM)
  · exact dim_pos_of_hasType X.split X.ρ_sq _ X.typeP
end GlobalTheory.CM.NumInh
