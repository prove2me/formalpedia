-- Prove2me | Theorems.hex_41.hex_79.Thm_ArcKayles192_PSPACE_QBFH_step_polytime
-- name    : ArcKayles192.PSPACE.QBFH.step_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:47.828131+00:00
-- url     : https://prove2.me/theorems/4179cda6-3c4a-5701-a7d3-f241c20c165a
-- title:
--   The TM2 step on fixed-width configuration codes is polynomial-time
-- statement:
--   **One machine step is polynomial-time on fixed-width codes.** For every `FinTM2` $M$ with finite output alphabet there is a function $h:\{0,1\}^*\to\{0,1\}^*$, computable in polynomial time by a Mathlib multi-stack machine, such that for every $P$ and every configuration $c$ that is good for space $P$ and whose successor is good for space $P$,
--
--   $$h\big(\langle 1^P,\ \mathrm{encCfg}(M,P,c)\rangle\big)=\mathrm{encCfg}\big(M,P,\mathrm{stepTotal}_M(c)\big).$$
--
--   Here $\langle\cdot,\cdot\rangle$ is `tupleCode`. One step of $M$ depends only on the label, the internal state and a bounded number of top symbols of each stack, and acts on each stack by popping a bounded number of symbols and pushing a bounded list. This turns the step into a finite table lookup followed by local rewriting of each stack block. Combined with the circuit compiler, it yields polynomial-size circuits for the step function.
-- source:
--   Standard Savitch / Stockmeyer–Meyer reduction from polynomial space to QBF; used for the PSPACE-hardness of Pos CNF cited in Bonnet, Arc Kayles is PSPACE-complete (STOC 2027 #192), §2.2 p.4 ([13] Schaefer 1978)

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

namespace ArcKayles192.PSPACE.QBFH
open Turing AMRangeAvoid.Characterization

theorem step_polytime (M : FinTM2) [Finite (M.Γ M.k₁)] :
    ∃ h : Bits → Bits, PolyTime h ∧ ∀ (P : ℕ) (c : CfgT M), Good M P c →
      Good M P (stepTotal M c) →
      h (tupleCode [List.replicate P true, encCfg M P c]) = encCfg M P (stepTotal M c) := by sorry

end ArcKayles192.PSPACE.QBFH
