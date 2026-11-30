-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.exists_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:16.447195+00:00
-- url     : https://prove2.me/submissions/621b616b-d514-4f1b-b045-f164fb832195

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Theorems.hex_2c.hex_5e.Thm_GlobalTheory_K5_OkBasis_finite_values

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable [Algebra ℚ_[p] L]
variable [FiniteDimensional ℚ_[p] L]
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (hφ : ∀ z, v (fromInt p L z) ≤ 1) (h0 : 0 < v (p : L)) (h1 : v (p : L) < 1) :
    ∃ (π : L) (E : ℕ), 0 < v π ∧ v π < 1 ∧ (∀ x, v x < 1 → v x ≤ v π) ∧ 1 ≤ E ∧ v π ^ E = v (p : L) := by
  have hfin : {γ : ℝ≥0 | (∃ x, v x = γ) ∧ v (p : L) ≤ γ ∧ γ < 1}.Finite := by
    refine ((finite_values v hφ h0 h1).insert (v (p : L))).subset ?_
    rintro γ ⟨h2, h3, h4⟩
    rcases h3.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h, h4.le⟩
  obtain ⟨γ, ⟨⟨π, rfl⟩, h3, h4⟩, hmax⟩ := Set.exists_max_image _ id hfin ⟨v (p : L), ⟨p, rfl⟩, le_rfl, h1⟩
  have hπ0 : 0 < v π := h0.trans_le h3
  have hπ : ∀ x, v x < 1 → v x ≤ v π := fun x hx => by
    rcases le_total (v (p : L)) (v x) with h | h
    · exact hmax _ ⟨⟨x, rfl⟩, h, hx⟩
    · exact h.trans h3
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one h0 h1.le hπ0 h4
  have hE : v π ^ n = v (p : L) := by
    refine le_antisymm ?_ hn'
    by_contra hlt
    have hpos : 0 < v π ^ n := pow_pos hπ0 n
    have h5 := hπ (p / π ^ n) (by rw [map_div₀, map_pow]; exact (div_lt_one hpos).2 (not_le.1 hlt))
    rw [map_div₀, map_pow, div_le_iff₀ hpos, ← pow_succ'] at h5
    exact absurd hn (not_lt.2 h5)
  refine ⟨π, n, hπ0, h4, hπ, ?_, hE⟩
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [pow_zero] at hE; exact absurd hE h1.ne'
  · exact h
end GlobalTheory.K5.OkBasis
