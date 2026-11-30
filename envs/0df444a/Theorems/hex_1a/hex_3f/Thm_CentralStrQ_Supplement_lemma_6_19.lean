-- Prove2me | Theorems.hex_1a.hex_3f.Thm_CentralStrQ_Supplement_lemma_6_19
-- name    : CentralStrQ.Supplement.lemma_6_19
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:00.250586+00:00
-- url     : https://prove2.me/theorems/1a3fbe22-ab37-5ba7-a8e9-b9bd61cbe0ac
-- title:
--   Lemma 6.19 — $\mathrm{PLCP}_{T_1}[j]=\lfloor \mathrm{PLCP}_{T_2}[(j-1)\delta+1]/\delta\rfloor$ for $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)\in[0\,.\,.\,\sigma_2)^{\delta|T_1|}$. Then for every $j\in[1\,.\,.\,|T_1|]$,
--
--   $$\mathrm{PLCP}_{T_1}[j]=\left\lfloor\frac{\mathrm{PLCP}_{T_2}[(j-1)\delta+1]}{\delta}\right\rfloor.$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. Here $\mathrm{PLCP}_T[j]=\mathrm{LCP}_T[\mathrm{SA}^{-1}_T[j]]$ is the permuted LCP array of Definition 3.13.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). The floor of the quotient is natural-number division.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.19, p.67 (PDF p.68)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.19, p.67 (PDF p.68): "Let σ1, σ2 ∈ Z≥2 satisfy σ2 ≤ σ1, and let T1 ∈ [0..σ1)+. Denote δ = 2⌈logσ2 σ1⌉ + 3 and T2 = extmapσ1,σ2(T1) ∈ [0..σ2)δ|T1| (Definition 4.21). Then, for every j ∈ [1..|T1|], it holds PLCPT1[j] = ⌊PLCPT2[(j−1)δ+1]/δ⌋ (see Definition 3.13)."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). `PLCP` is the published PLCP array (Definition 3.13); `⌊·/δ⌋` is natural-number division. -/
theorem lemma_6_19 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T₁.length →
      PLCP T₁ j = PLCP (extmap σ₁ σ₂ T₁) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) / (2 * Nat.clog σ₂ σ₁ + 3) := by sorry

end CentralStrQ.Supplement
