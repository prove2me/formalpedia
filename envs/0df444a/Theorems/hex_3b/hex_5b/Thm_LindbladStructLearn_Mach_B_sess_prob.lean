-- Prove2me | Theorems.hex_3b.hex_5b.Thm_LindbladStructLearn_Mach_B_sess_prob
-- name    : LindbladStructLearn.Mach.B.sess_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:26:38.764223+00:00
-- url     : https://prove2.me/theorems/3b5b9dbd-ca35-5eb9-b703-f6d19b4755bb
-- title:
--   Success probability of $r$ session rounds
-- statement:
--   Assume the stored Phase-I estimates are $\theta$-accurate, the revealed estimates so far are $\eta$-accurate, the query rule satisfies the smallness condition, and $2\varepsilon+4(3/4)^{\Gamma+1}+\theta\le t\eta$. Then the expected value of the indicator "all $T$ estimates are $\eta$-accurate" after $r$ more rounds is at least $1-r\,q$, where $q=K\cdot4e^{-\varepsilon^2m/48}$.
--
--   **Formalization Note** This is an auxiliary verification lemma for the learner `prog55 k` of Theorem 5.5, defined in `Definitions.Def_LindbladStructLearn_Learner55`. States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st` executes from `s` in at most `c` steps and ends in a state satisfying `Q`.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.5 (p.40): machine-level verification of the learner

import Mathlib
import Definitions.hex_29.hex_b2.Def_LindbladStructLearn_adjTermCoeff
import Definitions.hex_55.hex_39.Def_LindbladStructLearn_adjTermPauli
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_e7.hex_6e.Def_LindbladStructLearn_alg2Law
import Definitions.hex_1f.hex_70.Def_LindbladStructLearn_alg2Rounds
import Definitions.hex_50.hex_ab.Def_LindbladStructLearn_alg2Step
import Definitions.hex_a9.hex_2e.Def_LindbladStructLearn_alg2Weight
import Definitions.hex_f8.hex_31.Def_LindbladStructLearn_alg3Law
import Definitions.hex_0b.hex_f5.Def_LindbladStructLearn_alg4Iter
import Definitions.hex_ae.hex_1d.Def_LindbladStructLearn_Amat
import Definitions.hex_83.hex_eb.Def_LindbladStructLearn_ApproxDegLe
import Definitions.hex_d9.hex_a9.Def_LindbladStructLearn_b1Norm
import Definitions.hex_e7.hex_81.Def_LindbladStructLearn_boolChar
import Definitions.hex_ef.hex_de.Def_LindbladStructLearn_bornAmp
import Definitions.hex_28.hex_df.Def_LindbladStructLearn_branches
import Definitions.hex_1d.hex_a7.Def_LindbladStructLearn_chi
import Definitions.hex_77.hex_23.Def_LindbladStructLearn_confuses
import Definitions.hex_b4.hex_01.Def_LindbladStructLearn_coreProgram
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_dc.hex_46.Def_LindbladStructLearn_decodeLindblad
import Definitions.hex_da.hex_27.Def_LindbladStructLearn_deg
import Definitions.hex_5e.hex_73.Def_LindbladStructLearn_Eell
import Definitions.hex_a4.hex_e8.Def_LindbladStructLearn_eigenProj
import Definitions.hex_1b.hex_53.Def_LindbladStructLearn_Etrunc
import Definitions.hex_89.hex_c1.Def_LindbladStructLearn_expVec
import Definitions.hex_36.hex_da.Def_LindbladStructLearn_ext
import Definitions.hex_a0.hex_67.Def_LindbladStructLearn_FinDist_bind
import Definitions.hex_91.hex_40.Def_LindbladStructLearn_FinDist_expect
import Definitions.hex_40.hex_3c.Def_LindbladStructLearn_FinDist
import Definitions.hex_77.hex_5c.Def_LindbladStructLearn_FinDist_uniform
import Definitions.hex_f9.hex_d0.Def_LindbladStructLearn_Fvec
import Definitions.hex_c2.hex_c9.Def_LindbladStructLearn_goalInput
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_45.hex_10.Def_LindbladStructLearn_Idx
import Definitions.hex_7b.hex_00.Def_LindbladStructLearn_initState
import Definitions.hex_7e.hex_6c.Def_LindbladStructLearn_Instr
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_7e.hex_ca.Def_LindbladStructLearn_IsKLocal
import Definitions.hex_68.hex_1d.Def_LindbladStructLearn_IsLindbladParams
import Definitions.hex_2a.hex_67.Def_LindbladStructLearn_letterMul
import Definitions.hex_1a.hex_35.Def_LindbladStructLearn_letterPhase
import Definitions.hex_a5.hex_7b.Def_LindbladStructLearn_lindbladAdj
import Definitions.hex_de.hex_0e.Def_LindbladStructLearn_lindbladSuper
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_3c.hex_7d.Def_LindbladStructLearn_MState
import Definitions.hex_17.hex_f1.Def_LindbladStructLearn_ntr
import Definitions.hex_54.hex_11.Def_LindbladStructLearn_oneEigenProj
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_ac.hex_97.Def_LindbladStructLearn_pauliAvg
import Definitions.hex_0c.hex_e0.Def_LindbladStructLearn_pauliPhase
import Definitions.hex_b8.hex_b3.Def_LindbladStructLearn_pauliProd
import Definitions.hex_59.hex_91.Def_LindbladStructLearn_paulisOn
import Definitions.hex_6f.hex_b4.Def_LindbladStructLearn_Program
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_53.hex_79.Def_LindbladStructLearn_recordPair
import Definitions.hex_6a.hex_c6.Def_LindbladStructLearn_restrict
import Definitions.hex_52.hex_3c.Def_LindbladStructLearn_roundVec
import Definitions.hex_2d.hex_da.Def_LindbladStructLearn_Supplement_HamiltonianF
import Definitions.hex_a0.hex_9c.Def_LindbladStructLearn_Supplement_HamiltonianModel
import Definitions.hex_e2.hex_13.Def_LindbladStructLearn_Supplement_Learner
import Definitions.hex_ec.hex_cc.Def_LindbladStructLearn_Supplement_Session
import Definitions.hex_66.hex_9e.Def_LindbladStructLearn_toIdx
import Definitions.hex_0b.hex_93.Def_LindbladStructLearn_Vmat
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
open Classical in
theorem sess_prob {n : ℕ} {k : ℕ} {P : Program} (RP : RoundPlaced P k) {evo : ℝ → Super (Qubits n) (Qubits n)}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (Prm : RParams) (h : 0 < Prm.teta)
    (hd : 0 < Prm.delta) (hm : 0 < Prm.m) (ht : 0 < Prm.t)
    (N Cr : ℕ) (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k Prm h v0 ≤ Cr) (hCr : Cr ≤ N)
    (next : List (Idx n k → ℂ) → Idx n k → ℂ) (lamI : Idx n k → ℂ) (η θ ε : ℝ) (hη : 0 ≤ η) (hε0 : 0 ≤ ε) (hε : ε ≤ 12)
    (hnext : ∀ hh, 8 / 3 * (8 / 7 * (2 * b1Norm (ext (next hh)))) * k * Prm.t ≤ 3 / 4)
    (hbud : 2 * ε + 4 * (3 / 4) ^ (Prm.Gam h + 1) + θ ≤ Prm.t * η) (T : ℕ) :
    ∀ r (hh : List (Idx n k → ℂ)) (s : MState), hh.length + r = T → SInv n k Prm s →
      EAcc hn d0 (expVec Prm.t lamI) θ s → AccH Prm.t η lamI next hh →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-(ε ^ 2 * Prm.m / 48))))) ≤
        sessionExp P n k evo N next (fun h' _ =>
          if ∀ j < T, ‖Fvec Prm.t lamI (next (h'.take j)) - h'.getD j 0‖ ≤ η then 1 else 0) r hh s := by sorry
end LindbladStructLearn.Mach.B
