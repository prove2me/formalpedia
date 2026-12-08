-- Prove2me | Theorems.hex_3a.hex_14.Thm_RenyiGapFreeGirth_lemma_5_2
-- name    : RenyiGapFreeGirth.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:21.460507+00:00
-- url     : https://prove2.me/theorems/3a14d32a-1b11-5a93-92fb-04158ea9ed89
-- title:
--   Lemma 5.2 (Raw short-word traces): $\tau_{q_\ell}(P^{(\ell)}_w)=1_{\{w=e\}}$ for $|w|\le4\ell$
-- statement:
--   For every integer $\ell\ge2$ and every $w\in F_{128}$ with $|w|\le4\ell$, $\tau_{q_\ell}(P^{(\ell)}_w)=1_{\{w=e\}}$ (96), where $P^{(\ell)}_1,\dots,P^{(\ell)}_{128}$ are the raw permutation matrices (95) on $V_\ell$.
--
--   Differences from the source:
--   - encoding: the representation π(w) (27), (103) → evaluation of the reduced word of w at the generator matrices (inverse letters by matrix inverse); reason: the value of the unique extension of g_i ↦ P_i at w
--   - encoding: generators 1 ≤ i ≤ 128 → Fin 128 (0-based); reason: relabelling
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 5.2, p. 23

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 5.2 (Raw short-word traces)**, arXiv:2610.06533v1, p. 23.
For every integer `ℓ ≥ 2` and every `w ∈ F₁₂₈` with `|w| ≤ 4ℓ`, `τ_{q_ℓ}(P^{(ℓ)}_w) = 1{w = e}`
(96). -/
theorem lemma_5_2 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w : FreeGroup (Fin 128)) (hw : w.norm ≤ 4 * ℓ) :
    ntr (wordEval (rawPerm ℓ) w) = if w = 1 then 1 else 0 := by sorry

end RenyiGapFreeGirth
