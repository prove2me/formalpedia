-- Prove2me | Theorems.hex_0b.hex_69.Thm_GlobalTheory_CompanionTheory_ReesBasis_solve
-- name    : GlobalTheory.CompanionTheory.ReesBasis.solve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:12.207181+00:00
-- url     : https://prove2.me/theorems/0b69c639-6bd9-5077-b40f-0eebb4388270
-- title:
--   Rees Basis: solve
-- statement:
--   The Rees Basis construction uses the solve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordMem.lean#L175-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordMem.lean#L175-L191

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)

theorem GlobalTheory.CompanionTheory.ReesBasis.solve {φ₁ : T₁ ⟶ T₁} {c : ι → Λ} {p : ι → Prop}
    (hs : ∀ a, p a → ∀ r, ∀ x ∈ (Φ.S r).S T₁, ∃ y ∈ (Φ.S (r + 1)).S T₁,
      c a • (F.map φ₁).hom y - y = Φ.μ • x)
    (r : ℕ) (z : ι →₀ F.obj T₁) (hz : ∀ a, z a ∈ (Φ.S r).S T₁) (hp : ∀ a, ¬ p a → z a = 0) :
    ∃ u : ι →₀ F.obj T₁, (∀ a, u a ∈ (Φ.S (r + 1)).S T₁) ∧ (∀ a, ¬ p a → u a = 0) ∧
      ∀ a, c a • (F.map φ₁).hom (u a) - u a = Φ.μ • z a := by sorry
