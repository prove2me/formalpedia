-- Prove2me | Theorems.hex_24.hex_df.Thm_AMRangeAvoid_Characterization_Aux_sslb_soundness
-- name    : AMRangeAvoid.Characterization.Aux.sslb_soundness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:37.491321+00:00
-- url     : https://prove2.me/theorems/24df05e9-2c39-40a3-a130-8e662e1caaee
-- title:
--   Soundness 1/3 of the SSLB verifier of Theorem 3.3
-- statement:
--   Let $x$ encode a NO instance of Structured Set Lower Bound: $0<\tau$, $|S|\le\tau$ and $S\subseteq\operatorname{Im}(C)$. Then at most a third of the challenge strings $r$ of the prescribed length admit any accepting response for the shifted-hash verifier $V_{\mathrm{SSLB}}$ of Theorem 3.3:
--
--   $$3\cdot\bigl|\{r\in\{0,1\}^{R(|x|)}:\exists w\in\{0,1\}^{W(|x|)},\ V_{\mathrm{SSLB}}(x,r,w)=1\}\bigr|\ \le\ 2^{R(|x|)}.$$
--
--   In the source, the answerable set $G$ has density below $2^{2-2d}$ in the NO case, so for a fixed shift list the union of $\ell$ shifted copies has density at most $\eta=\ell2^{2-2d}\le1/2$, and a union bound over all $2^{\ell R}$ shift lists bounds the acceptance probability of the $t=\ell R+2$ independent challenge blocks by $2^{\ell R}\eta^t\le 1/4$.
--
--   **Formalization Note** Probabilities are replaced by the exact counting inequality above.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, Theorem 3.3, Soundness, printed p.16 (PDF p.18)

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem sslb_soundness : ∀ x ∈ SSLB.no,
    3 * sslbVerifier.answerableCount x ≤ 2 ^ (sslbVerifier.random.value x.length) := by sorry

end AMRangeAvoid.Characterization.Aux
