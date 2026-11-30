-- Prove2me | solution 1 for MassDataIdxSteps.stResZ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:04.679609+00:00
-- url     : https://prove2.me/submissions/1fbd12c2-ec5c-4433-ac8a-b38a9233321a

import Mathlib
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
import Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
import Theorems.hex_2f.hex_4b.Thm_MassDataIdxRes_resZ_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open NumberField Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
namespace MassDataIdxSteps
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (p : TypX X) (h : ResArith X p) : StResZ X p := by
  obtain ⟨hc, h1, h2⟩ := h
  have hg0 : gOf p ≠ 0 := by
    intro h0
    apply h2
    rw [h0, Nat.cast_zero]
    exact zero_mem _
  haveI := p.1.isMaximal
  haveI : Finite (𝓞 X.B.I.F ⧸ p.1.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hg0)
  letI : Fintype (𝓞 X.B.I.F ⧸ p.1.asIdeal) := Fintype.ofFinite _
  letI : Field (𝓞 X.B.I.F ⧸ p.1.asIdeal) := Ideal.Quotient.field _
  obtain ⟨n, hl, hcard⟩ := FiniteField.card (𝓞 X.B.I.F ⧸ p.1.asIdeal) (ringChar (𝓞 X.B.I.F ⧸ p.1.asIdeal))
  rw [← Nat.card_eq_fintype_card, hc] at hcard
  have hlP : ((ringChar (𝓞 X.B.I.F ⧸ p.1.asIdeal) : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hn : (n : ℕ) = 1 := by
    by_contra hne
    have h2n : 2 ≤ (n : ℕ) := by
      have := n.pos
      omega
    apply h2
    rw [hcard, Nat.cast_pow]
    exact Ideal.pow_le_pow_right h2n (Ideal.pow_mem_pow hlP n)
  haveI : Fact (gOf p).Prime := ⟨by rw [hcard, hn, pow_one]; exact hl⟩
  exact MassDataIdxRes.resZ_of p.1 (gOf p) hc h1 h2
end MassDataIdxSteps
