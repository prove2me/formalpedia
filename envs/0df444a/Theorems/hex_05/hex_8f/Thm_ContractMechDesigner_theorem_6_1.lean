-- Prove2me | Theorems.hex_05.hex_8f.Thm_ContractMechDesigner_theorem_6_1
-- name    : ContractMechDesigner.theorem_6_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:28.666769+00:00
-- url     : https://prove2.me/theorems/058f2911-0667-526a-8f06-b4a8bcc6c6ec
-- title:
--   Theorem 6.1 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$) — unknown $n\in[s:\ell]$, regular: PoDM$(s,\ell)=\frac\ell s O(\log\kappa)$, PoA$(s,\ell)=\frac\ell s O((\log\kappa)^2)$
-- statement:
--   There is an absolute $C>0$ such that for all $1\le s\le\ell$, every reward $r$ and every contribution law $F$ satisfying Assumption 2.3 with $\mathrm{supp}(F)=[\underline w,\bar w]$, $0\le\underline w\le\bar w\le r$, and every $\kappa\ge1$ with $\bar w\le\kappa\underline w$, one linear contract $\alpha\in[0,1]$ satisfies, for every $n\in[s,\ell]$ and every instance with $n$ agents sharing $r$ and $F$,
--   $U_{\mathrm{sb}}(n)\le C\frac\ell s(1+\log\kappa)U(\alpha,n)$ and $U_{\mathrm{fb}}(n)\le C\frac\ell s(1+\log\kappa)^2U(\alpha,n)$.
--
--   Differences from the source:
--   - encoding: $\mathrm{PoA}(s,\ell)=\min_\alpha\max_{n\in[s:\ell]}U_{\mathrm{fb}}(n)/U(\alpha,n)$ bounded → one $\alpha\in[0,1]$ with the multiplicative bound for every $n\in[s,\ell]$; reason: this bounds the min–max ($x/0=0$ avoided); the proof exhibits $\alpha^\dagger$
--   - reading: $\frac\ell s\cdot O_\kappa(\log\kappa)$, $\frac\ell s\cdot O_\kappa((\log\kappa)^2)$ → absolute $C$ with bounds $C\frac\ell s(1+\log\kappa)$, $C\frac\ell s(1+\log\kappa)^2$; reason: $\log\kappa=0$ at $\kappa=1$ while PoDM $\ge1$; the proof's bound $64\eta$ for $\bar w/\underline w\le4$ (p. 40) supports $1+\log\kappa$
--   - encoding: $\bar w/\underline w\le\kappa$ → $\bar w\le\kappa\,\underline w$; reason: same condition for $\underline w>0$, no division; at the printed $\underline w=0$ it forces $\bar w=0$, which $F(0)<1$ excludes, as the undefined printed ratio does
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 6.1, p. 22 (PDF 23); proof §C.9, pp. 50–53 (PDF 51–54)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 6.1, p. 22 (PDF 23); proof in §C.9, pp. 50–53 (PDF 51–54): for agents with
identical expected rewards `r` and regular contribution law `F` with `supp(F) = [w, w̄]`,
`0 ≤ w ≤ w̄ ≤ r`, `1 ≤ w̄/w ≤ κ`, if the principal only knows `n ∈ [s : ℓ]`, then
`PoDM(s, ℓ) = (ℓ/s)·O_κ(log κ)` and `PoA(s, ℓ) = (ℓ/s)·O_κ((log κ)^2)`.

**Formalization Note.** `PoA(s, ℓ) = min_α max_{n ∈ [s:ℓ]} U_fb(n)/U(α, n)`: an absolute `C` and,
for every admissible data, one linear contract `α ∈ [0, 1]` with
`U_sb(n) ≤ C (ℓ/s)(1 + log κ) U(α, n)` and `U_fb(n) ≤ C (ℓ/s)(1 + log κ)^2 U(α, n)` for every
`n ∈ [s, ℓ]` (this bounds the min–max; the proof exhibits `α†`). `1 + log κ` as in Theorem 4.1.
`w̄/w ≤ κ` is written `w̄ ≤ κ w`; with `w = 0` it forces `w̄ = 0`, which Assumption 2.3 (`F(0) < 1`)
excludes, so the printed `0 ≤ w` is kept. `1 ≤ s`. -/
theorem theorem_6_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s ℓ : ℕ) (r w wbar κ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        1 ≤ s → s ≤ ℓ → Assumption23 μ → μ.support = Icc w wbar → 0 ≤ w → w ≤ wbar →
        wbar ≤ r → 1 ≤ κ → wbar ≤ κ * w →
        ∃ α ∈ Icc (0 : ℝ) 1, ∀ {n m : ℕ} (I : Instance n m), s ≤ n → n ≤ ℓ →
          (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
          secondBest μ n ≤
              C * ((ℓ : ℝ) / s) * (1 + Real.log κ) * principalUtility I (linearContract m α) ∧
            firstBest μ n ≤
              C * ((ℓ : ℝ) / s) * (1 + Real.log κ) ^ 2 * principalUtility I (linearContract m α) := by sorry

end ContractMechDesigner
