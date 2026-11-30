-- Prove2me | Theorems.hex_36.hex_27.Thm_AvramDividend_BailOut_T1_db_integrable
-- name    : AvramDividend.BailOut.T1.db_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:46.509588+00:00
-- url     : https://prove2.me/theorems/36270ffd-dbb3-585f-b2b1-9032a298ac2f
-- title:
--   Integrability of the double-barrier dividends and injections at fixed times
-- statement:
--   Integrability of the double-barrier controls.
--
--   Let $X$ satisfy the standing assumptions, $a>0$, $x\in[0,a]$, and let $\bar\pi=(L,R)$ be a double-barrier policy on $[0,a]$ from $x$. Then for every fixed $T\ge0$ the cumulative dividends $L_T$ and the cumulative injections $R_T$ are integrable.
--
--   This is the finiteness input for the Dynkin-type identities behind Theorem 1.
-- source:
--   Avram, Palmowski, Pistorius (2007), Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Theorem 1 (proof), Section 4

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Definitions.hex_4f.hex_55.Def_BailOutVFIface

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

theorem db_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 a) {π : Policy Ω} (hπ : IsDoubleBarrier Lv a x π)
    (T : ℝ≥0) :
    Integrable (π.L T) P ∧ Integrable (π.R T) P := by sorry

end AvramDividend.BailOut.T1
