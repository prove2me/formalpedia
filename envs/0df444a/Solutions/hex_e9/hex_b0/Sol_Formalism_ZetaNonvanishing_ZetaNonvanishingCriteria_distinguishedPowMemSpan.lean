-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.distinguishedPowMemSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:11.695146+00:00
-- url     : https://prove2.me/submissions/a1fad93c-5ca3-4a3b-9f9f-6ea4ad3f4b9e

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
import Theorems.hex_cc.hex_06.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_ceil_le
import Theorems.hex_22.hex_24.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_exponent_trichotomy
import Theorems.hex_52.hex_6a.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_distinguished_pow_mem_span_of_trichotomy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution : SecondRelationTorsion := by
  unfold SecondRelationTorsion
  intro O _ ℓ _ hℓ ε u' w b r
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hden : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hfl : ⌊(b : ℝ) / (m : ℝ) ^ 2⌋₊ = b / m ^ 2 := by
    rw [← Nat.cast_pow]
    exact Nat.floor_div_eq_div _ _
  rw [hden, hfl]
  have hL : ∀ K, r * (m + 1) ≤ K * m → ⌈(r : ℝ) * ((m + 1 : ℕ) : ℝ) / (m : ℝ)⌉₊ ≤ K :=
    fun K hK => rel_ceil_le m r K (by omega) hK
  have hL0 : r = 0 → ⌈(r : ℝ) * ((m + 1 : ℕ) : ℝ) / (m : ℝ)⌉₊ = 0 := by
    rintro rfl
    simp
  have hb : b < (b / m ^ 2 + 1) * m ^ 2 := by
    have h1 := Nat.div_add_mod b (m ^ 2)
    have h2 := Nat.mod_lt b (pow_pos (by omega : 0 < m) 2)
    nlinarith [h1, h2]
  simp only [map_pow, Formalism.WindowSums.p1]
  apply distinguished_pow_mem_span_of_trichotomy
  intro k hk
  simp only [Nat.add_sub_cancel] at hk ⊢
  exact exponent_trichotomy m r (b / m ^ 2 + 1) b _ k (by omega) hb hL hL0 hk
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
