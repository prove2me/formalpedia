-- Prove2me | solution 1 for PositivityTheory.EqVol.fdEqual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:14.667155+00:00
-- url     : https://prove2.me/submissions/75990533-397c-4b3a-9c0c-8152b93bd0cb

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Theorems.hex_8e.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_exists_isFundamentalDomain_of_relIndex_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]
namespace PositivityTheory.EqVol
theorem _root_.solution : ∀ (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] (Γ₁ Γ₂ : Subgroup G) [Countable Γ₁] [Countable Γ₂] (s₁ s₂ : Set X), Γ₁.relIndex Γ₂ = Γ₂.relIndex Γ₁ → Γ₁.relIndex Γ₂ ≠ 0 → IsFundamentalDomain Γ₁ s₁ μ → IsFundamentalDomain Γ₂ s₂ μ → μ s₁ = μ s₂ := by
  intro G X _ _ _ _ μ _ Γ₁ Γ₂ _ _ s₁ s₂ he hne h₁ h₂
  have i1 : (Γ₁ ⊓ Γ₂).relIndex Γ₁ = Γ₂.relIndex Γ₁ := Subgroup.inf_relIndex_left _ _
  have i2 : (Γ₁ ⊓ Γ₂).relIndex Γ₂ = Γ₁.relIndex Γ₂ := Subgroup.inf_relIndex_right _ _
  obtain ⟨t₁, ht₁, m₁⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.exists_isFundamentalDomain_of_relIndex_ne_zero G X μ (Γ₁ ⊓ Γ₂) Γ₁ s₁ inf_le_left (by rw [i1, ← he]; exact hne) h₁
  obtain ⟨t₂, ht₂, m₂⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.exists_isFundamentalDomain_of_relIndex_ne_zero G X μ (Γ₁ ⊓ Γ₂) Γ₂ s₂ inf_le_right (by rw [i2]; exact hne) h₂
  have : Countable ↥(Γ₁ ⊓ Γ₂) := (Subgroup.inclusion_injective (inf_le_left : Γ₁ ⊓ Γ₂ ≤ Γ₁)).countable
  have e := ht₁.measure_eq ht₂
  rw [m₁, m₂, i1, i2, ← he] at e
  exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 hne) (ENNReal.natCast_ne_top _)).1 e
end PositivityTheory.EqVol
