-- Prove2me | Theorems.hex_04.hex_4c.Thm_PrivPrivSPA_maximum_mean_and_dispersion
-- name    : PrivPrivSPA.maximum_mean_and_dispersion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:37:03.328465+00:00
-- url     : https://prove2.me/theorems/044c1185-a3ac-5afc-beed-0a56f9e55d24
-- title:
--   A nondegenerate highest value has positive dispersion and an interior mean
-- statement:
--   Write $M=\max_i v_i$ and $m=\mathbb E[M]$. If $M$ varies on the support, $$0<m<\bar v,\qquad \mathbb E[(M-m)M]>0,$$ and some support profile has maximum strictly above $m$. These margins allow a small interval of posterior means around $m$.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Appendix A, proof of Lemma 3.5, p. 28, interval centering and use of nondegeneracy.

import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
open PrivPrivSPA MeasureTheory

theorem PrivPrivSPA.maximum_mean_and_dispersion {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hp : P.MaxNondegenerate) :
    0 < P.welMax ∧ P.welMax < P.vbar ∧ (∃ v ∈ P.pmf.support, P.welMax < maxv v) ∧
      0 < ∫ v, (maxv v - P.welMax) * maxv v ∂P.law := by sorry
