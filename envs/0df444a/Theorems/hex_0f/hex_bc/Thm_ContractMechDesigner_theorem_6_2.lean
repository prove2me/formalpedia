-- Prove2me | Theorems.hex_0f.hex_bc.Thm_ContractMechDesigner_theorem_6_2
-- name    : ContractMechDesigner.theorem_6_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:34.170696+00:00
-- url     : https://prove2.me/theorems/0fbcd7be-618e-573d-980a-e97fc26f68a0
-- title:
--   Theorem 6.2 (corrected: U_fb = E[(w_max)^+]) — unknown n ∈ [s:ℓ], MHR: PoA(s,ℓ) ≤ e²·ln(½(1−F(0))ℓ+1)/ln(½(1−F(0))s+1) + O(log log s·log ℓ/(log s)²)
-- statement:
--   For fixed $r$ and an MHR contribution law $F$ (Assumption 2.3) there are $C$ and $s_0\ge3$ such that for all $s_0\le s\le\ell$ one linear contract $\alpha\in[0,1]$ satisfies, for every $n\in[s,\ell]$ and every instance with $n$ agents sharing $r$ and $F$: $U_{\mathrm{sb}}(n)\le U_{\mathrm{fb}}(n)$ and
--   $$U_{\mathrm{fb}}(n)\le\Big(e^2\frac{\ln(\frac12(1-F(0))\ell+1)}{\ln(\frac12(1-F(0))s+1)}+C\frac{\log\log s\cdot\log\ell}{(\log s)^2}\Big)U(\alpha,n).$$
--
--   Differences from the source:
--   - encoding: $\mathrm{PoDM}(s,\ell)\le\mathrm{PoA}(s,\ell)\le B$ → $U_{\mathrm{sb}}(n)\le U_{\mathrm{fb}}(n)$ and one $\alpha$ with $U_{\mathrm{fb}}(n)\le B\,U(\alpha,n)$ for every $n\in[s,\ell]$; reason: this bounds both min–max ratios
--   - reading: $O_{s,\ell}(\log\log s\cdot\log\ell/(\log s)^2)$ → $\exists C,s_0$ (depending on $F$ and $r$), the bound for all $s_0\le s\le\ell$; reason: the asymptotics are in $s,\ell$ for fixed $F$; $s_0\ge3$ keeps $\log\log s>0$
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 6.2, p. 23 (PDF 24); proof §C.10, pp. 53–59 (PDF 54–60)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 6.2, p. 23 (PDF 24); proof in §C.10, pp. 53–59 (PDF 54–60): for agents with
identical expected rewards `r` and MHR contribution law `F`, if the principal only knows
`n ∈ [s : ℓ]`, then
`PoDM(s, ℓ) ≤ PoA(s, ℓ) ≤ e^2 · ln(½(1 − F(0))ℓ + 1)/ln(½(1 − F(0))s + 1)
+ O_{s,ℓ}(log log s · log ℓ/(log s)^2)`.

**Formalization Note.** For fixed `r` and `F` there are `C` and `s₀ ≥ 3` such that for all
`s₀ ≤ s ≤ ℓ` one linear contract `α ∈ [0, 1]` gives, for every `n ∈ [s, ℓ]`, `U_sb(n) ≤ U_fb(n)`
(hence `PoDM(s, ℓ) ≤ PoA(s, ℓ)`) and `U_fb(n) ≤ (e^2 L + C log log s · log ℓ/(log s)^2) U(α, n)`
with `L` the displayed ratio of logarithms. `U(α, n)` is the utility of any instance with `n` agents
sharing `r` and `F`. -/
theorem theorem_6_2 (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    (hmhr : IsMHR μ) :
    ∃ C : ℝ, ∃ s₀ : ℕ, 3 ≤ s₀ ∧ ∀ s ℓ : ℕ, s₀ ≤ s → s ≤ ℓ →
      ∃ α ∈ Icc (0 : ℝ) 1, ∀ {n m : ℕ} (I : Instance n m), s ≤ n → n ≤ ℓ →
        (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
        secondBest μ n ≤ firstBest μ n ∧
          firstBest μ n ≤
            (Real.log ((1 - cdf μ 0) * ℓ / 2 + 1) / Real.log ((1 - cdf μ 0) * s / 2 + 1) *
                Real.exp 2 +
              C * (Real.log (Real.log s) * Real.log ℓ / Real.log s ^ 2)) *
              principalUtility I (linearContract m α) := by sorry

end ContractMechDesigner
