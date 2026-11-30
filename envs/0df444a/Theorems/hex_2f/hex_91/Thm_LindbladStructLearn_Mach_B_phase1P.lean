-- Prove2me | Theorems.hex_2f.hex_91.Thm_LindbladStructLearn_Mach_B_phase1P
-- name    : LindbladStructLearn.Mach.B.phase1P
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:34:15.760386+00:00
-- url     : https://prove2.me/theorems/2f91d29b-6399-4397-afee-67007f87f881
-- title:
--   Phase I of the Theorem 5.5 learner inside a larger program
-- statement:
--   Let $P$ be a program that contains the phase-I code of `prog55 k`: the Algorithm 1 sampler (`Agrees`), the parameter block `PRE`, the copy block `COPY`, and a halt at $a_H$. Start from a running configuration $x$ at address $a_{PRE}$ whose integer memory holds $n$ and $T$ and whose real cells $1,2,3$ hold $t,\eta,\delta$, with no durations recorded. Then there is a family of halted configurations $H(G)$, indexed by the $M=M(k,n,t,\eta,\delta)$ experiment outcomes $G$, with the following properties.
--   1. For every horizon $W\ge\mathrm{phase1Cost}$, the output law is $\sum_G\prod_i w_t(G_i)\,[E(H(G))]$, where $w_t$ are the Born weights of the experiment at time $t$.
--   2. Every configuration reachable in $W$ steps is one of the $H(G)$.
--   3. Each $H(G)$ satisfies the session invariant `SInv`, has recorded $M$ durations equal to $t$, and has used at most $\mathrm{phase1Cost}$ additional work.
--   4. For each valid record $j$, the stored estimate is the empirical mean $\hat E_j=\frac1M\sum_i\mathrm{sample}_{j}(G_i)$.
--
--   **Formalization Note** This is an auxiliary lemma in the verification of the learner `prog13 k` of Supplement Theorem 5.13, defined in `Definitions.Def_LindbladStructLearn_Learner13`. That learner reuses the session learner `prog55 k` of Theorem 5.5 (`Definitions.Def_LindbladStructLearn_Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`. `DetRun P m s u` means that `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.13 (p.48), Algorithm 5 (p.46), Theorem 5.11 and Lemma 5.12 (pp.47–48): machine-level verification of the learner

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
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
open Classical in
theorem phase1P {P : Program} (k n T : ℕ) (hA : A1.Agrees P k) (hPRE : Placed P (aPRE k) ((PRE k).comp (aPRE k)))
    (hj71 : P[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71))) (hCOPY : Placed P 297 (COPY.comp 297))
    (hH : P[aH]? = some (.halt 12))
    (hk : 1 ≤ k) (hn : 1 ≤ n) (t η δ : ℝ) (ht : 0 < t) (htη : 0 < t * η) (hδ : 0 < δ)
    (evo : ℝ → Super (Qubits n) (Qubits n)) (M : ℕ) (hMd : M = Mval k n t η δ) (x : MState)
    (xo : x.output = none) (xd : x.durations = []) (x10 : x.core.ptrs 10 = 0)
    (xI : x.intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (T : ℤ) else 0)
    (x1 : x.core.mem 1 = t) (x2 : x.core.mem 2 = η) (x3 : x.core.mem 3 = δ) :
    ∃ H : (Fin M → Rd n) → MState,
      (∀ W, phase1Cost k n t η δ ≤ W → ∀ E : MState → Prop, mass P n evo W (setpc x (aPRE k)) E =
        ∑ G : Fin M → Rd n, (∏ i, wtt evo t (G i).1 (G i).2) * (if E (H G) then 1 else 0)) ∧
      (∀ W, phase1Cost k n t η δ ≤ W → ∀ s, Reach P n evo W (setpc x (aPRE k)) s → ∃ G, s = H G) ∧
      ∀ G, SInv n k (prmOf k n T t η δ) (H G) ∧ (H G).durations = List.replicate M t ∧
        (H G).work ≤ x.work + phase1Cost k n t η δ ∧
        ∀ jr < Kc k n, validD k (Dseq k n jr) →
          Ehat k (H G) jr = tsum k n M G jr * (1 / (M : ℂ)) := by sorry
end LindbladStructLearn.Mach.B
