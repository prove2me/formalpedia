-- Prove2me | Theorems.hex_2a.hex_c3.Thm_Young_Hybrid_shiftBound_le
-- name    : Young.Hybrid.shiftBound_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:57.977628+00:00
-- url     : https://prove2.me/theorems/2ac3db55-b23e-5614-83cb-1d4d64e5b72a
-- title:
--   ShiftBound with the assembly parameters
-- statement:
--   **$shiftBound$ with the assembly parameters.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Thm16Shift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Thm16Shift.lean#L36-L209

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid
set_option maxHeartbeats 800000

theorem Young.Hybrid.shiftBound_le {Cn Cf Kp Cd Cs Cm η Q T N Bw D Lam V K₄ : ℝ} {k n B J M : ℕ}
    (hCn : 0 ≤ Cn) (hCf : 0 ≤ Cf) (hKp : 0 ≤ Kp) (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hBw : 0 ≤ Bw) (hK₄ : 1 ≤ K₄) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcl : ∀ M : ℕ, 1 ≤ M → ((Nat.clog 2 M + 1 : ℕ) : ℝ) ≤ K₄ * (M : ℝ) ^ η)
    (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) (hD : 0 ≤ D)
    (hV : V = (Q * k * T * N) ^ η) (hLam : Lam = V / T)
    (hJM : J = Nat.clog 2 M) (hM1 : 1 ≤ M) (hMZ : (M : ℝ) ≤ 9 * (Q * k * T * N) ^ 3)
    (hB1 : 1 ≤ B) (hBZ : (B : ℝ) ≤ 146 * (Q * k * T * N) ^ 3) :
    shiftBound Cn Cf Kp Cd Cs Cm η n T Bw Q k N B J Lam D ≤
      (Cd * (2 * K₄ * 9) * (Cs * 146) * (2 * K₄)) * Cm *
        ((Cn * (K₄ * 146) * 146 * 36 ^ 3 * Bw) * ((Q * k * T * N) ^ (40 * η) *
            (Q ^ 2 * k * T / N * D)) +
          (2 * Kp * Cf * 146 ^ 5) * ((Q * k * T * N) ^ 41 / V ^ n)) := by sorry
