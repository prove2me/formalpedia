-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.PW.Lam_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:19.978388+00:00
-- url     : https://prove2.me/submissions/5dbe82ef-1994-487a-bade-dc8d78c65ea4

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_d4.hex_3c.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_shift
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution (hg : Continuous g) {N : ℕ}
    (hS : ∀ α β γ δ : ℕ, α + β + γ + δ < N → ∀ q : ℤ, abelian₂ g q (mono α β γ δ) = 0)
    (q : ℤ) : ∀ (e : ℕ) (α β γ δ α' β' γ' δ' : ℕ), α + β + γ + δ = N → δ' = δ + e →
      α + β = α' + β' → γ + δ = γ' + δ' → β + δ = β' + δ' →
      abelian₂ g q (mono α' β' γ' δ') = abelian₂ g q (mono α β γ δ) := by
  intro e
  induction e with
  | zero =>
    intro α β γ δ α' β' γ' δ' _ he h1 h2 h3
    have : α' = α ∧ β' = β ∧ γ' = γ ∧ δ' = δ := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl
  | succ e ih =>
    intro α β γ δ α' β' γ' δ' hN he h1 h2 h3
    obtain ⟨a, rfl⟩ : ∃ a, α' = a + 1 := ⟨α' - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, δ' = d + 1 := ⟨δ' - 1, by omega⟩
    have hsh := Lam_shift hg q a β' γ' d
    have hlow : abelian₂ g (q + 1) (mono a β' γ' d) = 0 := hS _ _ _ _ (by omega) _
    rw [hlow, sub_eq_zero] at hsh
    rw [hsh]
    exact ih α β γ δ a (β' + 1) (γ' + 1) d hN (by omega) (by omega) (by omega) (by omega)
end GroundTheory.Automorphic.ArchWhittakerC.PW
