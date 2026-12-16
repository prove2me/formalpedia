-- Prove2me | solution 2 for AlpoGe.primitive_nonvanishing_below_record_of_row
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:34:58.802094+00:00
-- url     : https://prove2.me/submissions/7da89cac-83b2-430b-924b-1537e62581be

import Definitions.hex_78.hex_7c.Def_AlpoGeB008
import Theorems.hex_e3.hex_76.Thm_OAI_NumberTheory_GRH_generalized_riemann_hypothesis

namespace BridgeErhAlpoGe

open scoped Classical

/-- The Generalized Riemann Hypothesis rules out zeros of a primitive Dirichlet `L`-function in the
half-plane `Re s > 1/2`: the trivial zeros are integers `≤ 0`. -/
theorem LFunction_ne_zero_of_half_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 := by
  intro h0
  have hnt : s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
    rintro ⟨n, hn, rfl⟩
    have hle : n ≤ 0 := by
      unfold OAI.NumberTheory.GRH.trivialZeros at hn
      split_ifs at hn with h1 h2
      · obtain ⟨k, rfl⟩ := hn; omega
      · obtain ⟨k, rfl⟩ := hn; omega
      · obtain ⟨k, rfl⟩ := hn; omega
    have : ((n : ℂ)).re ≤ 0 := by simpa using (Int.cast_nonpos.mpr hle : (n : ℝ) ≤ 0)
    linarith
  have := OAI.NumberTheory.GRH.generalized_riemann_hypothesis N χ hχ s h0 hnt
  linarith

end BridgeErhAlpoGe

theorem solution
    (_H : UpperTheory.GalStar.Row0b fun h rc => UpperTheory.Zero.LLC.IsRecT h rc) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ (0.8749570698 : ℝ) →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ hχ s hs _
  exact BridgeErhAlpoGe.LFunction_ne_zero_of_half_lt_re χ hχ hs
