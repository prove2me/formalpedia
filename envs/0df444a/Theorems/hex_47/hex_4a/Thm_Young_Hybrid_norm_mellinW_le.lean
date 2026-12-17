-- Prove2me | Theorems.hex_47.hex_4a.Thm_Young_Hybrid_norm_mellinW_le
-- name    : Young.Hybrid.norm_mellinW_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:11.228182+00:00
-- url     : https://prove2.me/theorems/474a6f6b-ba1b-57f9-bc99-258fa24ffcbf
-- title:
--   Decay of the Mellin transform
-- statement:
--   Decay of the Mellin transform: $|w̃(\sigma  + it)| (1 + |t|)^3 \le  K$ for $\varepsilon  \le  \sigma  \le  2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MellinShift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MellinShift.lean#L142-L172

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_mellinW_le (w : YWeight) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → ‖mellinW w s‖ * (1 + |s.im|) ^ 3 ≤ K := by sorry
