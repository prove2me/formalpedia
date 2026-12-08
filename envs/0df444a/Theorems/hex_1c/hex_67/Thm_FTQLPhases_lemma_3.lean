-- Prove2me | Theorems.hex_1c.hex_67.Thm_FTQLPhases_lemma_3
-- name    : FTQLPhases.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:38.156843+00:00
-- url     : https://prove2.me/theorems/1c674e22-1754-5000-92e5-58f3b7999088
-- title:
--   Lemma 3 — code spaces of LDPC qudit stabilizer codes with polynomial distance are stable
-- statement:
--   Let $\Sigma_V$ be the code space of a family of LDPC qudit stabilizer codes ($d\ge2$): every generator has weight $\le v_q$ and every qudit lies in at most $v_s$ generators, with $v_q,v_s$ independent of $n$. If the distance is $d_V\ge cn^a$ for constants $c,a>0$ and the decoding map $D_V$ is an isometry on $\Sigma_V$, then $\Sigma_V$ is stable.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: LDPC: generators supported on a finite number of qudits, each qudit in finitely many generators → weights ≤ v_q and degrees ≤ v_s with v_q, v_s independent of n; reason: the proof uses z = (v_q − 1)v_s independent of n
--   - encoding: distance d_V = Ω(n^a) → d_V ∈ ℕ∞ (⊤ if no nontrivial logical operator) with c n^a ≤ d_V for all k; reason: no instance changes; ⊤ avoids the junk value sInf ∅ = 0
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 3, p. 10 (proof in Appendix E 2)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 3, p. 10 (proof in Appendix E 2).
LDPC is read uniformly in `n`: every generator has weight `≤ v_q` and every qudit is in at most
`v_s` generators, `v_q, v_s` independent of `n`. `d_V = Ω(n^a)`: `d_V ≥ c n^a`. The decoding map
is an isometry on `Σ_V` (Section IV A). Every local dimension `d ≥ 2`.
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 3.** The code space of an LDPC qudit stabilizer code with distance `d_V = Ω(n^a)`,
`a > 0`, and isometric decoding map is stable. -/
theorem lemma_3 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (Cd : ∀ k, StabCode (V k) d) (hstab : ∀ k, (Cd k).IsStabilizer) (vq vs : ℕ)
    (hldpc : ∀ k, (Cd k).IsLDPC vq vs) (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hdist : ∀ k, ((c * (famSize V k : ℝ) ^ a : ℝ) : EReal) ≤ (((Cd k).distance : ℕ∞) : EReal))
    (DV : ∀ k, SupOp (Cfg (V k) d) Lg) (hDV : IsDecoding DV)
    (hiso : ∀ k, IsIsometricOn (DV k) (Cd k).codeStates) :
    IsStable (fun k => (Cd k).codeStates) DV := by sorry

end FTQLPhases
