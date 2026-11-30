-- Prove2me | Theorems.hex_1c.hex_ed.Thm_CentralStrQ_Supplement_lemma_7_19
-- name    : CentralStrQ.Supplement.lemma_7_19
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:16.457482+00:00
-- url     : https://prove2.me/theorems/1cedfefd-fed6-5642-a537-85eef415d469
-- title:
--   Lemma 7.19 — prefix special predecessor via $\Phi^{-1}$ on the reversed sequence
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge 2}$ and let $W[1\,.\,.\,m]$ be a sequence of $m\ge\sigma$ strings of common length $\ell\ge 1$ over $[0\,.\,.\,\sigma)$. Let $R[1\,.\,.\,m]$ be the reversed sequence, $R[j]=W[m+1-j]$, and let $T=\mathrm{seq\text{-}to\text{-}str}_\sigma(R)\in[0\,.\,.\,2\sigma)^*$ (Definition 4.25: $T=\bigodot_{j=1}^{m}\big(\overline{R[j]}\cdot\sigma\cdot\mathrm{increase}_\sigma(\mathrm{map}_{m,\sigma}(j-1))\big)$, where $\overline{Y}$ is the reversal of $Y$). Let $k=\lceil\log_\sigma m\rceil$ and $\gamma=\ell+k+1$. For every $i\in[1\,.\,.\,m]$ and $p\in[1\,.\,.\,\ell]$ let
--   $$q=(m-i)\gamma+\ell-p+1,\qquad q'=\Phi^{-1}_T[q],\qquad i'=m+1-\lceil q'/\gamma\rceil .$$
--   Then $q\in[1\,.\,.\,|T|]$, $i'\in[1\,.\,.\,m]$, and
--   $$\text{prefix-special-pred}_W(i,p)=\begin{cases} i' & \text{if } i'<i \text{ and } W[i'][1\,.\,.\,p]=W[i][1\,.\,.\,p],\\ -\infty & \text{otherwise.}\end{cases}$$
--
--   Here $\Phi^{-1}_T$ is the cyclic lexicographic-successor array (Definition 3.19: $\Phi^{-1}_T[\mathrm{SA}_T[r]]=\mathrm{SA}_T[r+1]$ for $r<|T|$ and $\Phi^{-1}_T[\mathrm{SA}_T[|T|]]=\mathrm{SA}_T[1]$), and $\text{prefix-special-pred}_W(i,p)$ is the largest $i'\in[1\,.\,.\,i)$ with $W[i'][1\,.\,.\,p]=W[i][1\,.\,.\,p]$, or $-\infty$ (Definition 3.30).
--
--   **Formalization Note.** $R$ is `W.reverse`; $\lceil q'/\gamma\rceil$ is `(q' + γ - 1) / γ`; $-\infty$ is `⊥`. The definitions are the published `seqToStr`, `PhiInv`, `prefixSpecialPred`, `strAt`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.19, p.96 (PDF p.97)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_ec.hex_d2.Def_CentralStrQ_Supplement_PrefixQueries
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_e1.hex_c6.Def_CentralStrQ_Supp_SeqToStr

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.19, p.96 (PDF p.97): "Let σ ∈ Z≥2, and let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet [0..σ). Let R[1..m] be the sequence satisfying R[j] = W[m+1−j] for every j ∈ [1..m]. Denote T = seq-to-strσ(R) ∈ [0..2σ)* (Definition 4.25), k = ⌈logσ m⌉, and γ = ℓ + k + 1. For every i ∈ [1..m] and p ∈ [1..ℓ], let q = (m−i)γ + ℓ − p + 1 ∈ [1..|T|], q′ = Φ⁻¹T[q], and i′ = m + 1 − ⌈q′/γ⌉ ∈ [1..m]. Then, it holds prefix-special-predW(i, p) = i′ if i′ < i and W[i′][1..p] = W[i][1..p], −∞ otherwise."

**Formalization Note.** Strings are `List ℕ` with 1-based positions; a sequence `W[1..m]` of `m` strings of length `ℓ` over `[0..σ)` is `IsSeq σ m ℓ W` (entry `i − 1` of the list is `W[i]`), `X ∈ [0..σ)^+` is `IsStr σ X ∧ X ≠ []`. `seq-to-str_σ` is the published `seqToStr` (Definition 4.25, with the reversal `rev(W[i])` that the text layer of the manuscript drops). The manuscript's text layer also drops the overlines of `X̄` (reversal) in the patterns `X̄·c`; they are restored here (`X.reverse ++ [c]`), as on the rendered page. `RangeBeg` is the published `rangeBeg`, and `RangeEnd(P, T) = RangeBeg(P, T) + |Occ(P, T)|` is written out with `Occ(P, T) = {j ∈ [1..|T|] : j + |P| ≤ |T| + 1, T[j..j+|P|) = P}` (Definition 3.1). The reversed sequence `R` (with `R[j] = W[m+1−j]`) is `W.reverse`. `k = ⌈log_σ m⌉` is `Nat.clog σ m`, `⌈q′/γ⌉` is `(q′ + γ − 1) / γ`, `W[i]` is `strAt W i`, `Φ⁻¹` is the published `PhiInv` (Definition 3.19), `prefix-special-pred` the published `prefixSpecialPred` (Definition 3.30) with `−∞ = ⊥`. The membership claims `q ∈ [1..|T|]` and `i′ ∈ [1..m]` are part of the conclusion. -/
theorem lemma_7_19 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) :
    let R := W.reverse
    let T := seqToStr σ R
    let k := Nat.clog σ m
    let γ := ℓ + k + 1
    ∀ i p : ℕ, 1 ≤ i → i ≤ m → 1 ≤ p → p ≤ ℓ →
      let q := (m - i) * γ + ℓ - p + 1
      let q' := PhiInv T q
      let i' := m + 1 - (q' + γ - 1) / γ
      (1 ≤ q ∧ q ≤ T.length) ∧ (1 ≤ i' ∧ i' ≤ m) ∧
        prefixSpecialPred W i p =
          if i' < i ∧ (strAt W i').take p = (strAt W i).take p then (i' : WithBot ℕ) else ⊥ := by sorry

end CentralStrQ.Supplement
