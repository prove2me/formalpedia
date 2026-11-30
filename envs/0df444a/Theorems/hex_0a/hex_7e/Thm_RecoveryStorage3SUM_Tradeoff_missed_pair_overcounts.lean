-- Prove2me | Theorems.hex_0a.hex_7e.Thm_RecoveryStorage3SUM_Tradeoff_missed_pair_overcounts
-- name    : RecoveryStorage3SUM.Tradeoff.missed_pair_overcounts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:10:00.852706+00:00
-- url     : https://prove2.me/theorems/0a7ea893-b453-5413-86a2-148d3ad5fc2a
-- title:
--   Claim 4.9 sharpness: a missed pair with sum $\ne c$ makes $z(c)>\mathrm{count}(c)$
-- statement:
--   A missed preimage makes the computed value an overcount, the sharpness of the recovery hypothesis in Claim 4.9, Section 4.3, p.13, and Section 1.1, p.4.
--
--   Let $Q\subseteq\mathbb Z\times\mathbb Z$ be finite (the pairs of $A'\times B'$ in the class of $r$), let $\mathrm{out}$ be the output of $\mathrm{Recover}(r)$, and let $c$ be a target. If some $x\in Q$ with $x_1+x_2\ne c$ is not in $\mathrm{out}$, then
--
--   $$\mathrm{count}_{A'\times B'}(c)=\bigl|\{y\in Q: y_1+y_2=c\}\bigr|<|Q|-\bigl|\{y\in\mathrm{out}\cap Q: y_1+y_2\ne c\}\bigr| .$$
--
--   In a clean run the right side is $z_j(c)$, since $|Q|=\mathrm{cong}(r)$. So a recovery that silently misses a single preimage with sum different from $c$ undercounts the subtracted term, and $z_j(c)$ is strictly larger than the true count. The hypothesis 'outputs all of $M_r$' in Claim 4.9 therefore cannot be weakened to a partial recovery on $A'\times B'$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('Recovery that silently misses a preimage would undercount the last term, which is the second challenge'), p.4; Claim 4.9 and its proof, p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sharpness of Claim 4.9, p.13 (and Section 1.1: "Recovery that silently misses a preimage
would undercount the last term"): if the output misses some pair `x ∈ Q` (the pairs of
`A' × B'` in the class) whose sum differs from `c`, then
`z(c) = |Q| - |{y ∈ out ∩ Q : sum ≠ c}|` strictly exceeds `count_{A'×B'}(c)`. -/
theorem missed_pair_overcounts (Q out : Finset (ℤ × ℤ)) (c : ℤ) (x : ℤ × ℤ) (hxQ : x ∈ Q)
    (hxc : x.1 + x.2 ≠ c) (hxo : x ∉ out) :
    ((Q.filter (fun x => x.1 + x.2 = c)).card : ℤ) <
      (Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
