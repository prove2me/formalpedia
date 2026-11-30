-- Prove2me | Theorems.hex_21.hex_70.Thm_ChenCapacityTerminals_Exact_Checks_appA_exact_counts
-- name    : ChenCapacityTerminals.Exact.Checks.appA_exact_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:18.737292+00:00
-- url     : https://prove2.me/theorems/2170b216-15be-58f7-90f0-8f801e58fc18
-- title:
--   Appendix C: exact counts of Proposition A.1 for $d=512,\dots,8192$
-- statement:
--   This reproduces a computational check reported in Appendix C of the source, "Adversarial optima": "Exact counts check Proposition A.1 for powers of two $d=512$ through $8192$."
--
--   For each $d\in\{512,1024,2048,4096,8192\}$ take the parameters of the construction of Proposition A.1:
--   - $n=d^2$ vertices;
--   - $k=d/4$ clusters of $b=d-1$ vertices, and $c=64$ anchors;
--   - $F=n-(kb+1+c+18d)$ fillers;
--   - $z_h=d+h$ for odd $h<128$, with $W=\sum_h z_h$;
--   - $A=bW-c$, $\lambda=kA$ and $e=\lfloor\lambda/(16d)\rfloor+1$.
--
--   Then all of the following hold:
--   1. $4kb=n-d$, so $|S|=(n-\sqrt n)/4$;
--   2. $2n\le3F$, i.e. at least $2n/3$ fillers;
--   3. $(d/64)\cdot16d\le F$, i.e. the private supporters fit among the fillers;
--   4. $16(d/64)=d/4$, the number of forced probes;
--   5. $\lambda<b^2W$, so a proper union of clusters costs more than $S$;
--   6. $\lambda<16de$, so a supported pair costs more than $S$;
--   7. $32\,b(d+127)<A$ and $32e\le A$, i.e. every individual tail is light;
--   8. $(c+2)b+c<67d$, the cluster mass bound.
--
--   **Formalization Note.** All quantities are natural numbers, with truncated division and subtraction exactly as in the source's formulas. The statement is closed and checked by evaluation over $d=512\cdot2^j$, $j<5$. The general versions are `ChenCapacityTerminals.Exact.AppA.construction_numbers` and `ChenCapacityTerminals.Exact.AppA.construction_sizes`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix C 'Adversarial optima' (p. 16: 'Exact counts check Proposition A.1 for powers of two d = 512 through 8192'); construction and proof of Proposition A.1 (pp. 13-14).

import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

open Finset

namespace ChenCapacityTerminals.Exact.Checks

theorem appA_exact_counts :
    ∀ j ∈ range 5,
      -- d = 512, 1024, 2048, 4096, 8192 and the parameters of Proposition A.1
      let d := 512 * 2 ^ j
      let n := d ^ 2
      let k := d / 4
      let b := d - 1
      let c := 64
      let F := n - (k * b + 1 + c + 18 * d)
      let W := (range 64).sum fun i => d + (2 * i + 1)
      let A := b * W - c
      let lam := k * A
      let e := lam / (16 * d) + 1
      -- |S| = k b = (n - √n)/4, fillers ≥ 2n/3, private supporters fit, d/4 forced probes
      4 * (k * b) = n - d ∧ 2 * n ≤ 3 * F ∧ (d / 64) * (16 * d) ≤ F ∧ 16 * (d / 64) = d / 4 ∧
      -- uniqueness: proper unions pay b² W > k A, supporters pay 16 d e > λ
      lam < b ^ 2 * W ∧ lam < 16 * d * e ∧
      -- tails are light: b (d + 127) < A/32 and e ≤ A/32; the cluster mass is below 67 d
      32 * (b * (d + 127)) < A ∧ 32 * e ≤ A ∧ (c + 2) * b + c < 67 * d := by sorry

end ChenCapacityTerminals.Exact.Checks
