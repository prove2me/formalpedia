-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.exists_isSplittingField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:47.70141+00:00
-- url     : https://prove2.me/submissions/ebbd4e51-0290-48c1-ab88-618a3c135464

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_e2.hex_0a.Thm_GlobalTheory_KZ_ES_RootGal_mem_rootSet_field
import Theorems.hex_6e.hex_66.Thm_GlobalTheory_KZ_ES_RootGal_lev_sl
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_KZ_ES_RootGal_exists_orbit_poly
import Theorems.hex_7f.hex_2f.Thm_GlobalTheory_KZ_ES_RootGal_exists_primitive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) (M₀ M m : ℕ) (hM : 0 < M) (hd : M₀ ∣ M) (hm : 0 < m) (U : X.K)
    (hU : Lev X M U) : ∃ Q : Polynomial (levF X M₀), Q.IsSplittingField (levF X M₀) (rootF X M₀ M m U) := by
  obtain ⟨B, hB⟩ := exists_orbit_poly X M₀ M hM
  obtain ⟨f₀, hf₀, hgen⟩ := exists_primitive X M₀ M hM hd
  obtain ⟨Q₁, hQ₁, -, hr₁⟩ := hB 1 one_pos f₀ hf₀
  obtain ⟨Q₂, hQ₂, -, hr₂⟩ := hB m hm U hU
  have hne : Q₁ * Q₂ ≠ 0 := (hQ₁.mul hQ₂).ne_zero
  have hE : rootF X M₀ M m U = adjoin (levF X M₀) ((Q₁ * Q₂).rootSet (AlgebraicClosure X.K)) := by
    apply le_antisymm
    · refine adjoin_le_iff.2 ?_
      rintro y (⟨f, hf, rfl⟩ | hy)
      · refine (adjoin_simple_le_iff.2 (subset_adjoin _ _ ?_)) (hgen f hf)
        refine (mem_rootSet_field hne _).2 ?_
        rw [map_mul, (hr₁ _).2 ⟨1, Subgroup.one_mem _, by rw [pow_one, map_one, X.sl_one]⟩, zero_mul]
      · refine subset_adjoin _ _ ((mem_rootSet_field hne _).2 ?_)
        rw [map_mul, (hr₂ _).2 hy, mul_zero]
    · refine adjoin_le_iff.2 ?_
      intro y hy
      have h := (mem_rootSet_field hne _).1 hy
      rw [map_mul, mul_eq_zero] at h
      rcases h with h | h
      · obtain ⟨γ, -, h⟩ := (hr₁ y).1 h
        rw [pow_one] at h
        rw [h]
        exact algebraMap_mem_rootF X M₀ M m U (lev_sl X hf₀ γ)
      · exact subset_adjoin _ _ (Or.inr ((hr₂ y).1 h))
  refine ⟨Q₁ * Q₂, ?_⟩
  rw [hE]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
end GlobalTheory.KZ.ES.RootGal
