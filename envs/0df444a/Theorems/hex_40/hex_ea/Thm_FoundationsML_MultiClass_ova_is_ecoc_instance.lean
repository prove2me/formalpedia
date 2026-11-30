-- Prove2me | Theorems.hex_40.hex_ea.Thm_FoundationsML_MultiClass_ova_is_ecoc_instance
-- name    : FoundationsML.MultiClass.ova_is_ecoc_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:23:16.234056+00:00
-- url     : https://prove2.me/theorems/40eaa1c4-6bc4-4705-919f-948d6b30c633
-- title:
--   OVA is a special instance of ECOC: loss decoding with $M^{\rm OVA}$ equals $\operatorname{argmax}_l f_l$
-- statement:
--   This makes precise the remark of Section 9.4.3 that one-versus-all (OVA) is a special instance of loss-based ECOC decoding.
--
--   Let $k$ be the number of classes and let $M^{\rm OVA}\in\{-1,+1\}^{k\times k}$ be the OVA code matrix, with $m_{ll}=+1$ on the diagonal and $m_{lj}=-1$ off the diagonal. Let $f_1(x),\dots,f_k(x)$ be the scores of the $k$ one-versus-all classifiers at a point $x$. Let $L:\mathbb R\to\mathbb R$ be a loss such that $u\mapsto L(u)-L(-u)$ is strictly decreasing; this holds, for example, for the exponential loss $e^{-u}$ and the logistic loss. Then a class $l$ minimizes the ECOC decoding objective (9.19),
--   $$
--   l\in\operatorname*{argmin}_{l'\in[k]}\sum_{j=1}^k L\big(m_{l'j}f_j(x)\big),
--   $$
--   if and only if it maximizes the OVA score (9.16), $l\in\operatorname*{argmax}_{l'}f_{l'}(x)$.
--
--   Hence, for such losses, loss-based ECOC decoding with the OVA matrix is exactly the OVA classifier (9.16).
--
--   **Formalization Note** The rows of the code matrix are written as `if l = j then 1 else -1`. Both argmin and argmax are expressed by universally quantified inequalities, so ties are allowed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.3, eq. (9.19) and the paragraph on OVA/OVO as ECOC instances (p. 232), with OVA rule (9.16) (p. 229)

import Mathlib

namespace FoundationsML.MultiClass

theorem ova_is_ecoc_instance {k : ℕ} (L : ℝ → ℝ) (hL : StrictAnti (fun u => L u - L (-u)))
    (f : Fin k → ℝ) (l : Fin k) :
    (∀ l' : Fin k, ∑ j, L ((if l = j then (1 : ℝ) else -1) * f j) ≤
        ∑ j, L ((if l' = j then (1 : ℝ) else -1) * f j)) ↔ (∀ l' : Fin k, f l' ≤ f l) := by sorry

end FoundationsML.MultiClass
