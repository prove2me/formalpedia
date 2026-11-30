-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagModel.grTens_exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:55.150455+00:00
-- url     : https://prove2.me/submissions/9079c8b1-fc52-417a-900f-c591eaac664e

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_FlagModel_exists_gen
import Theorems.hex_48.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_FlagModel_tens_isGenAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagModel
theorem _root_.solution {S : Type} [Fintype S] {r : S → ℕ} (L : S → Lat ξ E) (b₀ : ∀ σ, Fin (r σ) → E)
    (a : (Σ σ, Fin (r σ)) → ℤ) (T : Set (Cpt ξ)) (h : ∀ σ, (L σ).IsFlagVBOn T (b₀ σ)) (p : Cpt ξ) (hp : p ∈ T) :
    ∃ c, (Lat.grTens L b₀ a).IsGenAt p c := by
  have hq : ∀ q : Σ σ, Fin (r σ), ∃ c, ((L q.1).gr (b₀ q.1) q.2).IsGenAt p c :=
    fun q => exists_gen (L q.1) T (b₀ q.1) (h q.1) p hp q.2
  choose s hs using hq
  exact ⟨_, tens_isGenAt _ a p s hs⟩
end GlobalTheory.CompanionTheory.Ar.FlagModel
