-- Prove2me | Theorems.hex_00.hex_84.Thm_SampMinEnt_lemma_5_2
-- name    : SampMinEnt.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:12:24.333948+00:00
-- url     : https://prove2.me/theorems/0084a217-a1ea-533a-ac48-3376184b193c
-- title:
--   Lemma 5.2 (corrected: $\rho_{AB}\neq0$ in (ii)), p. 18 — positivity, dimension bound, subadditivity, recombination chain rule, and the $H_{\min}$ consequences
-- statement:
--   For nonnegative operators, with $\operatorname{supp}\rho_B\subseteq\operatorname{supp}\sigma_B$ wherever $\sigma$ appears:
--   (i) if $\rho_{AB}$ is classical on $A$, then $H(A|B)_\rho\ge0$;
--   (ii) if $\sigma_B\le\rho_B$ and $\rho_{AB}\neq0$, then $H(A|B)_{\rho/\sigma}\le H_0(A)=\log\dim H_A$; in particular $H(A|B)_\rho\le H_0(A)$ for $\rho_{AB}\ne0$; and $H(B|C)_{\rho/\sigma}\ge H(AB|C)_{\rho/\sigma}-H_0(A)$ for any $\rho_{ABC}$, $\sigma_C$;
--   (iii) $H(A|B)_{\rho/\sigma}\ge H(A|BC)_{\rho/\sigma}$ for any $\rho_{ABC}$, $\sigma_{BC}$ (with $\sigma_B=\operatorname{tr}_C\sigma_{BC}$);
--   (iv) $H(AB|C)_{\rho/\sigma}\ge H(A|BC)_\rho+H(B|C)_{\rho/\sigma}$ for any $\rho_{ABC}$, $\sigma_C$;
--   and, as stated after the proof, (ii) and (iii) give $H_{\min}(B|C)_\rho\ge H_{\min}(AB|C)_\rho-H_0(A)$ and $H_{\min}(A|B)_\rho\ge H_{\min}(A|BC)_\rho$ for any nonnegative $\rho_{ABC}$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: (ii) H(A|B)_{ρ/σ} ≤ H_0(A) and H(A|B)_ρ ≤ H_0(A) for any ρ_AB → the same for ρ_AB ≠ 0; reason: the paper's own convention (p. 17) sets H = +∞ at ρ_AB = 0, so the printed bound fails there (ρ = 0, σ = 0 satisfies σ_B ≤ ρ_B); the proof divides by tr ρ_AB > 0. Excluded case: ρ_AB = 0 only. See DISPROOF.md
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
--   - encoding: σ_B = tr_C σ_BC on the left of (iii) (omitted identities) → ptraceRight σ; reason: the omitted-identity convention of p. 15
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 5.2, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 5.2 (Properties of min-entropy), p. 18: "(i) (Positivity
for classical systems) Let ρ_AB = Σ_a |a⟩⟨a| ⊗ ρ^a_B be classical on A. Then H(A|B)_ρ ≥ 0.
(ii) (Dimension bound) For any ρ_AB and σ_B with σ_B ≤ ρ_B, we have H(A|B)_{ρ/σ} ≤ H_0(A), where
H_0(A) = log dim H_A. In particular, H(A|B)_ρ ≤ H_0(A). More generally H(B|C)_{ρ/σ} ≥
H(AB|C)_{ρ/σ} − H_0(A) for any ρ_ABC and σ_C. (iii) (Subadditivity) H(A|B)_{ρ/σ} ≥ H(A|BC)_{ρ/σ}
for any ρ_ABC and σ_BC. (iv) (Recombination-chain-rule) H(AB|C)_{ρ/σ} ≥ H(A|BC)_ρ + H(B|C)_{ρ/σ}
for any ρ_ABC and σ_C." After the proof: "(ii) and (iii) directly translate into the statements
H_min(B|C)_ρ ≥ H_min(AB|C)_ρ − H_0(A), H_min(A|B)_ρ ≥ H_min(A|BC)_ρ for the min-entropy."
Standing assumptions (p. 15, footnote 14): operators are nonnegative and supp ρ_B ⊆ supp σ_B.
-/
/-!
Correction in (ii), first part: the paper's convention `H = +∞` at `ρ_AB = 0` (p. 17) makes the
printed bound false for `ρ_AB = 0`, so `ρ_AB ≠ 0` is assumed there (and in "in particular").
`ρ_ABC` is an operator on `A ⊗ (B ⊗ C)`; `assocL` regroups it on `(A ⊗ B) ⊗ C`; `ρ_BC = tr_A ρ_ABC`,
`ρ_AB = tr_C ρ_ABC`, `σ_B = tr_C σ_BC`.
-/

namespace SampMinEnt

/-- Lemma 5.2 (i)-(iv) and the two min-entropy consequences of (ii), (iii) stated after its proof,
with `ρ_AB ≠ 0` added in the first part of (ii). -/
theorem lemma_5_2 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] :
    -- (i) positivity for classical `A`
    (∀ ρ : Matrix (a × b) (a × b) ℂ, ρ.PosSemidef → IsClassicalOn ρ → 0 ≤ condEntSelf ρ) ∧
    -- (ii) dimension bound, for `σ_B ≤ ρ_B` and `ρ_AB ≠ 0`
    (∀ (ρ : Matrix (a × b) (a × b) ℂ) (σ : Matrix b b ℂ), ρ.PosSemidef → σ.PosSemidef →
      SuppLE (ptraceLeft ρ) σ → LoewnerLE σ (ptraceLeft ρ) → ρ ≠ 0 →
        condEnt ρ σ ≤ (H0 a : EReal)) ∧
    (∀ ρ : Matrix (a × b) (a × b) ℂ, ρ.PosSemidef → ρ ≠ 0 → condEntSelf ρ ≤ (H0 a : EReal)) ∧
    (∀ (ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ) (σ : Matrix c c ℂ), ρ.PosSemidef →
      σ.PosSemidef → SuppLE (ptraceLeft (ptraceLeft ρ)) σ →
        condEnt (assocL ρ) σ - (H0 a : EReal) ≤ condEnt (ptraceLeft ρ) σ) ∧
    -- (iii) subadditivity
    (∀ (ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ) (σ : Matrix (b × c) (b × c) ℂ),
      ρ.PosSemidef → σ.PosSemidef → SuppLE (ptraceLeft ρ) σ →
        condEnt ρ σ ≤ condEnt (ptraceRight (assocL ρ)) (ptraceRight σ)) ∧
    -- (iv) recombination chain rule
    (∀ (ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ) (σ : Matrix c c ℂ), ρ.PosSemidef →
      σ.PosSemidef → SuppLE (ptraceLeft (ptraceLeft ρ)) σ →
        condEntSelf ρ + condEnt (ptraceLeft ρ) σ ≤ condEnt (assocL ρ) σ) ∧
    -- consequences for the min-entropy (p. 18): `H_min(B|C) ≥ H_min(AB|C) − H_0(A)` and
    -- `H_min(A|B) ≥ H_min(A|BC)`
    (∀ ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ, ρ.PosSemidef →
      Hmin (assocL ρ) - (H0 a : EReal) ≤ Hmin (ptraceLeft ρ)) ∧
    (∀ ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ, ρ.PosSemidef →
      Hmin ρ ≤ Hmin (ptraceRight (assocL ρ))) := by sorry

end SampMinEnt
