-- Prove2me | Theorems.hex_0f.hex_72.Thm_SharpQCap_claim_S3
-- name    : SharpQCap.claim_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:30.50803+00:00
-- url     : https://prove2.me/theorems/0f727f29-e593-5601-8319-aec3217819ef
-- title:
--   Claim (proof of Lemma S3) — $\hat q(e)=0$ whenever $|e|>t$ for a multilinear $q$ of degree $\le t$
-- statement:
--   Let $q:\{0,1\}^n\to\mathbb R$ be a real multilinear polynomial of degree at most $t$, i.e. a real combination of monomials $m_T(x)=\prod_{i\in T}x_i$ with $|T|\le t$. Then its normalized Hadamard transform $\hat q(e)=2^{-n}\sum_xq(x)(-1)^{e\cdot x}$ vanishes for every $e$ of Hamming weight $|e|>t$.
--
--   Differences from the source:
--   - generalization: the claim for the normalized NOR-approximating polynomial q of the proof of Lemma S3 → every real multilinear polynomial of degree at most t; reason: the printed argument checks monomials m_T with |T| ≤ t and uses nothing else about q; the q of the proof is such a polynomial, so the Lean statement specializes to the source claim
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Claim (unnumbered, proof of Lemma S3), p. 13

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, proof of Lemma S3, p. 13:
"Write `q̂(e) := 2^{−n} ∑_x q(x)(−1)^{e·x}` for the normalized Hadamard transform … Claim:
`q̂(e) = 0` whenever `|e| > t`. It suffices to check this for a monomial `m_T(x) = ∏_{i∈T} xᵢ` with
`|T| ≤ t`."
-/

namespace SharpQCap

/-- **Claim (proof of Lemma S3).** The Hadamard transform of a real multilinear polynomial of
degree at most `t` on `{0,1}ⁿ` vanishes on every `e` of Hamming weight `|e| > t`. -/
theorem claim_S3 (n t : ℕ) (q : (Fin n → Bool) → ℝ) (hq : IsMultilinearDegLE q t)
    (e : Fin n → Bool) (he : t < weight e) : hadamard q e = 0 := by sorry

end SharpQCap
