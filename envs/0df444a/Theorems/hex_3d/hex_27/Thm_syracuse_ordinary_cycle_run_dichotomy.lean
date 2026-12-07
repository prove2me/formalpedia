-- Prove2me | Theorems.hex_3d.hex_27.Thm_syracuse_ordinary_cycle_run_dichotomy
-- name    : syracuse_ordinary_cycle_run_dichotomy
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T19:28:01.383805+00:00
-- url     : https://prove2.me/theorems/3d2768d0-10e1-51e2-94a5-7effe2bfda9e
-- title:
--   Run dichotomy for ordinary Syracuse cycles above the baseline
-- statement:
--   Let $w$ be a word of positive integers of length $p$ and sum $H$ with $3^p<2^H$, $D=2^H-3^p$, and let $c$ be the Syracuse affine constant. Assume $D\mid c(w^{(i)})$ for every rotation $w^{(i)}$ (so $X_i=c(w^{(i)})/D$ are the odd states of an ordinary Syracuse cycle of the map $x\mapsto(3x+1)/2^{v_2(3x+1)}$, with $w^{(i)}$ read from $X_i$), the baseline $X_i\ge2310000$ for all $i$, and the Padé-type input $H\ln2-p\ln3>1/(2^{100}p^{75})$. Call $i$ a *low run entry* if the cyclically previous letter of $w$ is at least $2$ and $X_i\le B_p:=2^{100}p^{76}$, and call a stretch from one low run entry to the next one (cyclically) a *low return*. Let $h$ be the number of letters of $w$ that are at least $2$ (the number of runs, i.e. of local minima of the shortcut orbit) and $\delta=\log_2 3$. Then for every integer $R\ge1$, either some low return contains more than $R$ runs, or
--   $$h>\frac{(\delta-1)\,R\,p}{(\delta^{R}-1)\Bigl(\log_2(B_p+1)+\frac{1}{2310000\ln2}+\frac{R-1}{B_p\ln2}\Bigr)}.$$
--
--   For fixed $R$ the second alternative is $h\gg_R p/\log p$. So a hypothetical cycle with few runs relative to $p/\log p$ must contain a single long stretch between consecutive low points with many runs; this is where the [additive area law](https://prove2.me/theorems/d812a4b3-3ee3-52bc-a141-ebb88f03db6e) is still open. Since the first alternative forces $h>R$, taking $R$ of order $\log p$ also gives an unconditional lower bound $h\gg\log p$.
--
--   **Formalization Note.** Low run entries are passed as a predicate characterized by the hypothesis `hlow`; the Padé input is a hypothesis (it follows from published linear-form estimates for large $p$); primitivity is stated for compatibility with related nodes but not needed.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_ordinary_cycle_run_dichotomy (w : List ℕ) (R : ℕ) (hR : 1 ≤ R)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (hbaseline : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hpade : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3)
    (lowRun : ℕ → Prop)
    (hlow : ∀ i : ℕ, lowRun i ↔ (i < w.length ∧
      2 ≤ w.getD ((i + w.length - 1) % w.length) 0 ∧
      syracuseAffineConstant (w.rotate i) / (2 ^ w.sum - 3 ^ w.length) ≤ 2 ^ 100 * w.length ^ 76)) :
    (∃ i d : ℕ, lowRun i ∧ 1 ≤ d ∧ d ≤ w.length ∧ lowRun ((i + d) % w.length) ∧
        (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) ∧
        R < ((Finset.range d).filter (fun t => 2 ≤ w.getD ((i + t) % w.length) 0)).card) ∨
    ((Real.logb 2 3 - 1) * R * w.length /
        ((Real.logb 2 3 ^ R - 1) *
          (Real.logb 2 ((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76 + 1) +
            1 / (2310000 * Real.log 2) +
            ((R : ℝ) - 1) / (((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76) * Real.log 2))) <
      ((w.filter (fun a => 2 ≤ a)).length : ℝ)) := by
  sorry
