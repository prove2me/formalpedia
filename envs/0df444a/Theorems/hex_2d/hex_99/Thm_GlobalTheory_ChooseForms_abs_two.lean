-- Prove2me | Theorems.hex_2d.hex_99.Thm_GlobalTheory_ChooseForms_abs_two
-- name    : GlobalTheory.ChooseForms.abs_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:03.716623+00:00
-- url     : https://prove2.me/theorems/2d990ce3-5424-55a0-a00a-3019f01e617b
-- title:
--   Choose Forms: abs two
-- statement:
--   The Choose Forms construction uses the abs two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L266-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L266-L324

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {K : Type} [Field K] [TopologicalSpace K] [DiscreteTopology K] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {r : ℕ}
variable {ρ : Representation K Γ (Fin r → K)}
variable {ρ' : Representation K Γ (Fin r → K)} (cj : Γ →* Γ) (hcj : Continuous cj) (ε : Γ → K)
  (hε : ∀ g v w, ρ g v ⬝ᵥ ρ' g w = ε g * (v ⬝ᵥ w)) (hεc : ∀ g, ε (cj g) = ε g)
  (L : Subgroup Γ) (ho : IsOpen (L : Set Γ)) (hn : L.Normal) (hc : ∀ g ∈ L, cj g ∈ L)
  (hL : ∀ g ∈ L, ρ g = 1) (hL' : ∀ g ∈ L, ρ' g = 1)
omit [IsTopologicalGroup Γ]
include hcj hε hεc

theorem GlobalTheory.ChooseForms.abs_two (hcc : ∀ g, cj (cj g) = g) (A : (Fin r → K) ≃ₗ[K] (Fin r → K))
    (hA : ∀ g m, A (ρ (cj g) m) = ρ' g (A m))
    (S : Submodule K (H1 ρ)) (S' : Submodule K (H1 ρ')) [Module.Finite K S] [Module.Finite K S']
    (hd : Module.finrank K S = Module.finrank K S') :
    ∃ R₀ : ℕ, ∀ L : Subgroup Γ, IsOpen (L : Set Γ) → L.Normal → (∀ g ∈ L, cj g ∈ L) → (∀ g ∈ L, ρ g = 1) →
      (∀ g ∈ L, ρ' g = 1) →
      (∀ (n : ℕ) (x : Fin n → Z1 ρ) (y : Fin n → Z1 ρ'),
        LinearIndependent K (fun a => (Submodule.Quotient.mk (x a) : H1 ρ)) →
        (∀ a g, (y a).1 (cj g) = A ((x a).1 g)) → ∀ c : Fin n → Fin n → K,
        (∀ h ∈ L, ∑ a, ∑ b, c a b * fm cj (x a) (y b) h = 0) → ∀ a b, c a b = c b a) →
      ∃ (h : Fin R₀ → Γ) (U : Subgroup Γ), (∀ a, h a ∈ L) ∧ IsOpen (U : Set Γ) ∧
        U.Normal ∧ ∀ (R : ℕ) (φ : Fin R → Γ), (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) → Body cj S S' φ 1 := by sorry
