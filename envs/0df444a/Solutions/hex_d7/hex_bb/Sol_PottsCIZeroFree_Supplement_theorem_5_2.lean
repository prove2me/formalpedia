-- Prove2me | solution 1 for PottsCIZeroFree.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T14:10:19.199562+00:00
-- url     : https://prove2.me/submissions/6faf272e-537b-4ac5-b492-330e6bb804a7

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_90.hex_a9.Def_PottsCIZeroFree_Supplement_fieldNormPinned
import Theorems.hex_39.hex_63.Thm_PottsCIZeroFree_Supplement_polydisc_strict_vigoda
import Theorems.hex_5d.hex_44.Thm_PottsCIZeroFree_Supplement_polydisc_critical_line
import Theorems.hex_bd.hex_48.Thm_PottsCIZeroFree_Supplement_polydisc_carlson_vigoda
import Theorems.hex_a9.hex_7e.Thm_PottsCIZeroFree_Supplement_polydisc_high_girth

/-!
# Theorem 5.2 (Lee–Yang polydisc, three regimes)

Regimes (ii) and (iii) are the platform theorems `polydisc_carlson_vigoda` and
`polydisc_high_girth`.  Regime (i) is reduced, by the exact integer case split of the paper's
appendix (`lem:int-reduction`), to three cases: `Δ ≥ 125` (then `q ≥ 1.809Δ`, regime (ii)),
`q > 11Δ/6` (`polydisc_strict_vigoda`), and the critical pairs `(Δ, q) = (6j, 11j)`
(`polydisc_critical_line`).  The arithmetic lemmas below are copied from the paper's Lean
formalization (module `ZeroFreeness.Potts.Regions.Arithmetic`).
-/

open Classical

namespace PottsCIZeroFree.Supplement.T52Arith


/-- Every integer point on the critical line is exactly `(6j,11j)`. -/
theorem critical_line_integer {Δ q : ℕ} (hline : 6 * q = 11 * Δ) :
    ∃ j : ℕ, Δ = 6 * j ∧ q = 11 * j := by
  have hdiv : 6 ∣ Δ := by omega
  obtain ⟨j, hj⟩ := hdiv
  exact ⟨j, hj, by omega⟩

/-- `lem:int-reduction`, with the paper's real-valued threshold. -/
theorem integer_reduction {Δ q : ℕ} (hΔ : 3 ≤ Δ) (hΔmax : Δ ≤ 124)
    (hq : ((11 / 6 : ℝ) - 1 / 84000) * Δ ≤ q) :
    (11 / 6 : ℝ) * Δ < q ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 20 ∧ Δ = 6 * j ∧ q = 11 * j := by
  by_cases hs : (11 / 6 : ℝ) * Δ < q
  · exact Or.inl hs
  right
  have hu : (q : ℝ) ≤ (11 / 6 : ℝ) * Δ := le_of_not_gt hs
  have hmax : (Δ : ℝ) ≤ 124 := by exact_mod_cast hΔmax
  have hlow : (11 * Δ : ℝ) < 6 * q + 1 := by linarith
  have hn : 11 * Δ < 6 * q + 1 := by exact_mod_cast hlow
  have hn' : 6 * q ≤ 11 * Δ := by exact_mod_cast (show (6 * q : ℝ) ≤ 11 * Δ by linarith)
  have he : 6 * q = 11 * Δ := by omega
  obtain ⟨j, hjΔ, hjq⟩ := critical_line_integer he
  exact ⟨j, by omega, by omega, hjΔ, hjq⟩

/-- Degree two is strictly above the original Vigoda line. -/
theorem nearVigoda_degree_two {q : ℕ}
    (hq : ((11 / 6 : ℝ) - 1 / 84000) * 2 ≤ q) :
    4 ≤ q ∧ (11 / 6 : ℝ) * 2 < q := by
  have hr : (3 : ℝ) < q := by linarith
  have hn : 3 < q := by exact_mod_cast hr
  constructor
  · omega
  · have hr' : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
    linarith

/-- Large degrees in regime (i) automatically meet the CV colour threshold. -/
theorem nearVigoda_implies_cv {Δ q : ℕ}
    (hq : ((11 / 6 : ℝ) - 1 / 84000) * Δ ≤ q) :
    (1809 / 1000 : ℝ) * Δ ≤ q := by
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  linarith

/-- The complete arithmetic case split used for the coupling inputs. -/
theorem nearVigoda_regime_cases {Δ q : ℕ} (hΔ : 2 ≤ Δ)
    (hq : ((11 / 6 : ℝ) - 1 / 84000) * Δ ≤ q) :
    (125 ≤ Δ ∧ (1809 / 1000 : ℝ) * Δ ≤ q) ∨
    (11 / 6 : ℝ) * Δ < q ∨
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 20 ∧ Δ = 6 * j ∧ q = 11 * j := by
  by_cases hlarge : 125 ≤ Δ
  · exact Or.inl ⟨hlarge, nearVigoda_implies_cv hq⟩
  right
  by_cases htwo : Δ = 2
  · subst Δ
    exact Or.inl (nearVigoda_degree_two hq).2
  exact integer_reduction (by omega) (by omega) hq

end PottsCIZeroFree.Supplement.T52Arith

open PottsCIZeroFree PottsCIZeroFree.Supplement in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) :
    ((11 / 6 - 1 / 84000 : ℝ) * Δ ≤ q →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
        PolydiscZeroFree q (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ) θ) ∧
    (125 ≤ Δ ∧ (1809 / 1000 : ℝ) * Δ ≤ q →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
        PolydiscZeroFree q (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ) θ) ∧
    (3 ≤ Δ ∧ Δ + 3 ≤ q →
      ∃ gLY : ℕ, 3 ≤ gLY ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
        PolydiscZeroFree q
          (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ ∧ (gLY : ℕ∞) ≤ G.egirth) θ) := by
  refine ⟨fun hq => ?_, fun ⟨hΔ', hq⟩ => polydisc_carlson_vigoda q Δ hΔ' hq,
    fun ⟨hΔ3, hq⟩ => polydisc_high_girth q Δ hΔ3 hq⟩
  rcases T52Arith.nearVigoda_regime_cases hΔ hq with ⟨hd, hc⟩ | hs | ⟨j, _, _, hd, hc⟩
  · exact polydisc_carlson_vigoda q Δ hd hc
  · exact polydisc_strict_vigoda q Δ hΔ hs
  · exact polydisc_critical_line q Δ hΔ (by omega)
