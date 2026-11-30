-- Prove2me | Theorems.hex_03.hex_cf.Thm_RecoveryStorage3SUM_Sampler_uniformVec_prob
-- name    : RecoveryStorage3SUM.Sampler.uniformVec_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:20:00.985696+00:00
-- url     : https://prove2.me/theorems/03cffa86-0e81-4893-b74b-fe5ec8d8e6d2
-- title:
--   $K$ independent uniform draws from $[m]$
-- statement:
--   For $m\ge1$ and $K\in\mathbb N$, the sampler that draws $K$ values $v_0,\dots,v_{K-1}$ independently and uniformly from $[m]$ has the uniform law on $[m]^K$: for every event $E\subseteq[m]^K$,
--
--   $$\Pr_{\mathrm{uniformVec}(K,m)}[E]=\frac{|\{v\in[m]^K: E(v)\}|}{m^K}.$$
--
--   Together with the coin-law identity for samplers, this recovers the non-adaptive coin bridge: $K$ consecutive coin instructions with bound $m$ produce a uniform vector of $[m]^K$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, randomness model of §2, p.6

import Mathlib
import Definitions.hex_a8.hex_e2.Def_RecoveryStorage3SUM_Sampler

set_option autoImplicit false

namespace RecoveryStorage3SUM.Sampler

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Sampler

theorem uniformVec_prob (K m : ℕ) (hm : 0 < m)
    (E : (Fin K → ℕ) → Prop) :
    (Sampler.uniformVec K m).prob E =
      unifProb (Fintype.piFinset fun _ : Fin K => Finset.range m) E := by sorry

end RecoveryStorage3SUM.Sampler
