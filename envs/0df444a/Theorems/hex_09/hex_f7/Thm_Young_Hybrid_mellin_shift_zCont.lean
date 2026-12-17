-- Prove2me | Theorems.hex_09.hex_f7.Thm_Young_Hybrid_mellin_shift_zCont
-- name    : Young.Hybrid.mellin_shift_zCont
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:29.318036+00:00
-- url     : https://prove2.me/theorems/09f77733-6cbd-554b-8e1d-16adee5b676d
-- title:
--   Prop 5.3, analytic core
-- statement:
--   **Prop 5.3, analytic core**: the Mellin step for $Z_{c,d}$ of Lemma 5.1. The main term is $w̃(1) X P(1) \nu _c(1) \delta _d^{(c)}(1)$, with $P(1) = \zeta (2)\zeta (3)/\zeta (6)$ ($eProd_one$).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MellinShift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MellinShift.lean#L460-L502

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

theorem Young.Hybrid.mellin_shift_zCont (w : YWeight) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1)
    {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) :
    HasSum (fun n ↦ zCoef c d n * w.w (n / X))
      (mellinW w 1 * X * (eProd 1 * nuFac c 1 * deltaFac c d 1) + 1 / (2 * Real.pi) *
        ∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * zCont c d (ε + y * I)) := by sorry
