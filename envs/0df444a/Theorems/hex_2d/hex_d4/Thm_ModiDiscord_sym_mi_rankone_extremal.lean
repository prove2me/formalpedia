-- Prove2me | Theorems.hex_2d.hex_d4.Thm_ModiDiscord_sym_mi_rankone_extremal
-- name    : ModiDiscord.sym_mi_rankone_extremal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:40.859282+00:00
-- url     : https://prove2.me/theorems/2dd49620-dfa4-5042-814f-d40d2a7da62f
-- title:
--   Sec. II.I.2, Eq. (35) — the local-measurement mutual information is maximised by rank-one extremal POVMs (corrected: $(1+p)$ read $(1-p)$)
-- statement:
--   For every finite-dimensional state $\rho_{AB}$, with $I(a:b)$ the mutual information of $p_{ab}=\mathrm{tr}((E_a\otimes F_b)\rho_{AB})$:
--   1. fine-graining the POVM of $A$, or of $B$, does not decrease $I(a:b)$;
--   2. (Eq. (35)) for $E_a=pE^{(1)}_a+(1-p)E^{(0)}_a$ and fixed $F$, $I(a:b)\le p\,I^{(1)}+(1-p)\,I^{(0)}$; likewise in $B$'s POVM for fixed $E$;
--   3. the supremum of $I(a:b)$ over all pairs of finite-outcome POVMs is attained by a pair of rank-one POVMs, each extreme in its POVM set.
--
--   Differences from the source:
--   - correction: Eq. (35): … ≤ p S(p^(1)_ab‖p^(1)_a p_b) + (1 + p) S(p^(0)_ab‖p^(0)_a p_b) → (1 − p) · outcomeMI ρ E⁰ F; reason: typo: joint convexity has weights p and 1 − p; with 1 + p the right side is not the convex combination (and the inequality is trivially weaker)
--   - reading: 'mutual information of measurement results is maximized by an extremal POVM' (rank-one by the fine-graining argument) → ∃ rank-one POVMs E, F, each extreme in its POVM set, with I(a:b) equal to the supremum over all pairs; reason: the optimality claim as attainment
--   - encoding: joint convexity of S(p_ab‖p_a p_b) → convexity of outcomeMI ρ · F (and of outcomeMI ρ E ·); reason: classical relative entropy S(p_ab‖p_a p_b) is the mutual information I(a:b), as the page notes
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.I.2, Eq. (35), p. 11

import Definitions.hex_4f.hex_5c.Def_ModiDiscord_Measurements
import Definitions.hex_b5.hex_84.Def_DattaDiscord_IsRankOnePOVM

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Local-measurement mutual information is maximised by rank-one extremal POVMs** (Modi et al.,
arXiv:1112.6238v3, Sec. II.I.2, Eq. (35), p. 11). For every finite-dimensional state `ρ_AB`, with
`I(a:b)` the mutual information of `p_ab = tr(E_a ⊗ F_b ρ_AB)`: (i) fine-graining the POVM of `A`
or of `B` does not decrease `I(a:b)`; (ii) `I(a:b)` is convex in `A`'s POVM for fixed `F` and in
`B`'s POVM for fixed `E` (Eq. (35), read with `1 − p`); (iii) the supremum of `I(a:b)` over all
pairs of finite-outcome POVMs is attained by a pair of rank-one POVMs each extreme in its POVM set. -/
theorem sym_mi_rankone_extremal {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ (n m : ℕ) (E : Fin n → Matrix A A ℂ) (F : Fin m → Matrix B B ℂ) (k : Fin n → ℕ)
        (Ef : (a : Fin n) → Fin (k a) → Matrix A A ℂ),
        QAlgorithms.IsPOVM E → QAlgorithms.IsPOVM F → (∀ a j, (Ef a j).PosSemidef) →
        (∀ a, ∑ j, Ef a j = E a) →
        outcomeMI ρ E F ≤ outcomeMI ρ (fun aj : (a : Fin n) × Fin (k a) => Ef aj.1 aj.2) F) ∧
    (∀ (n m : ℕ) (E : Fin n → Matrix A A ℂ) (F : Fin m → Matrix B B ℂ) (l : Fin m → ℕ)
        (Ff : (b : Fin m) → Fin (l b) → Matrix B B ℂ),
        QAlgorithms.IsPOVM E → QAlgorithms.IsPOVM F → (∀ b j, (Ff b j).PosSemidef) →
        (∀ b, ∑ j, Ff b j = F b) →
        outcomeMI ρ E F ≤ outcomeMI ρ E (fun bj : (b : Fin m) × Fin (l b) => Ff bj.1 bj.2)) ∧
    (∀ (n m : ℕ) (E₁ E₀ : Fin n → Matrix A A ℂ) (F : Fin m → Matrix B B ℂ) (p : ℝ),
        QAlgorithms.IsPOVM E₁ → QAlgorithms.IsPOVM E₀ → QAlgorithms.IsPOVM F → 0 ≤ p → p ≤ 1 →
        outcomeMI ρ (fun a => (p : ℂ) • E₁ a + ((1 - p : ℝ) : ℂ) • E₀ a) F ≤
          p * outcomeMI ρ E₁ F + (1 - p) * outcomeMI ρ E₀ F) ∧
    (∀ (n m : ℕ) (E : Fin n → Matrix A A ℂ) (F₁ F₀ : Fin m → Matrix B B ℂ) (p : ℝ),
        QAlgorithms.IsPOVM E → QAlgorithms.IsPOVM F₁ → QAlgorithms.IsPOVM F₀ → 0 ≤ p → p ≤ 1 →
        outcomeMI ρ E (fun b => (p : ℂ) • F₁ b + ((1 - p : ℝ) : ℂ) • F₀ b) ≤
          p * outcomeMI ρ E F₁ + (1 - p) * outcomeMI ρ E F₀) ∧
    (∃ (n m : ℕ) (E : Fin n → Matrix A A ℂ) (F : Fin m → Matrix B B ℂ),
        DattaDiscord.IsRankOnePOVM E ∧ IsExtremePOVM E ∧
        DattaDiscord.IsRankOnePOVM F ∧ IsExtremePOVM F ∧
        outcomeMI ρ E F = symClassicalCorr ρ) := by sorry

end ModiDiscord
