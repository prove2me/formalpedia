-- Prove2me | solution 1 for GlobalTheory.Per.DirectSumHT.finrank_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:24:19.041155+00:00
-- url     : https://prove2.me/submissions/d358e1f7-fc7f-4407-b926-850628967118

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DirectSumHT
namespace GlobalTheory.Per.DirectSumHT
theorem _root_.solution {L A A₁ A₂ : Type} [Field L] [AddCommGroup A] [Module L A] [AddCommGroup A₁] [Module L A₁]
    [AddCommGroup A₂] [Module L A₂] (i₁ : A₁ →ₗ[L] A) (i₂ : A₂ →ₗ[L] A) (p₁ : A →ₗ[L] A₁) (p₂ : A →ₗ[L] A₂)
    (h11 : ∀ x, p₁ (i₁ x) = x) (h22 : ∀ x, p₂ (i₂ x) = x) (h12 : ∀ x, p₁ (i₂ x) = 0) (h21 : ∀ x, p₂ (i₁ x) = 0)
    (hs : ∀ x, i₁ (p₁ x) + i₂ (p₂ x) = x)
    (S : Submodule L A) (S₁ : Submodule L A₁) (S₂ : Submodule L A₂)
    [FiniteDimensional L S₁] [FiniteDimensional L S₂]
    (a₁ : ∀ x ∈ S₁, i₁ x ∈ S) (a₂ : ∀ x ∈ S₂, i₂ x ∈ S) (b₁ : ∀ x ∈ S, p₁ x ∈ S₁) (b₂ : ∀ x ∈ S, p₂ x ∈ S₂) :
    finrank L S = finrank L S₁ + finrank L S₂ := by
  let f : S →ₗ[L] S₁ × S₂ := (p₁.restrict b₁).prod (p₂.restrict b₂)
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have e1 : p₁ x = 0 := congrArg (fun y : S₁ × S₂ => (y.1 : A₁)) hx
      have e2 : p₂ x = 0 := congrArg (fun y : S₁ × S₂ => (y.2 : A₂)) hx
      apply Subtype.ext
      have := hs x
      rw [e1, e2, map_zero, map_zero, add_zero] at this
      exact this.symm
    · rintro ⟨y₁, y₂⟩
      refine ⟨⟨i₁ y₁ + i₂ y₂, S.add_mem (a₁ _ y₁.2) (a₂ _ y₂.2)⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change p₁ (i₁ y₁ + i₂ y₂) = y₁
        rw [map_add, h11, h12, add_zero]
      · apply Subtype.ext
        change p₂ (i₁ y₁ + i₂ y₂) = y₂
        rw [map_add, h21, h22, zero_add]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod]
end GlobalTheory.Per.DirectSumHT
