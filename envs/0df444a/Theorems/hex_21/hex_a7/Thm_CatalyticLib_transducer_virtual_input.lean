-- Prove2me | Theorems.hex_21.hex_a7.Thm_CatalyticLib_transducer_virtual_input
-- name    : CatalyticLib.transducer_virtual_input
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:41:50.500745+00:00
-- url     : https://prove2.me/theorems/21a702b1-9223-5b2a-afca-098e9fab8a84
-- title:
--   A register program on the output of a logspace transducer can be run on the transducer's input
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$. The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output.
--
--   Let $U$ be a machine, $k$ a constant and $P$ a program with $R$ registers. There are a number $E$ of extra registers, constants $c$ and $q$, and a program $P'$ with $R+E+2$ registers such that the following holds. Let $w$ and $y$ be strings such that $U$ on input $w$, with an empty catalytic tape, halts within $(|w|+2)^k$ steps with output $y$ and work head on the first $k\,\ell(|w|)$ cells. Let $W\ge c\,\ell(|w|)$. If $P$ on input $y$ at width $W$ goes from a state $s$ whose input head is at most $|y|+1$ to a state $s'$ in $t$ steps, and $\hat s$ represents $s$ on the real input $w$, then $P'$ on input $w$ at width $W$ goes from $\hat s$ to a state representing $s'$ in at most $(|w|+2)^q\,(t+1)$ steps.
--
--   A state $\hat s$ represents $s$ when its first $R$ registers are those of $s$, its first extra register holds the input head of $s$, its catalytic tape, catalytic head and output are those of $s$, its extra registers are below $2^W$ and its input head is at most $|w|+1$.
--
--   This packages the two lemmas used for the logspace-uniform circuit evaluation theorems: a program written for a virtual input can be run through a reader subroutine, and a logspace transducer yields such a reader for its output.
-- source:
--   Standard simulation lemmas used to prove closure under logspace reductions (composition by recomputation); no single source. Stated for the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

theorem transducer_virtual_input (U : CatalyticMatching.General.Machine) (k R : ℕ)
    (P : CatalyticMatching.Impl.Prog R) :
    ∃ (E c q : ℕ) (P' : CatalyticMatching.Impl.Prog (R + (E + 2))),
      ∀ (w y : List Bool),
        CatalyticNC2.Evaluates U w [] y (k * CatalyticMatching.General.logBudget w.length)
          ((w.length + 2) ^ k) →
        ∀ W : ℕ, c * CatalyticMatching.General.logBudget w.length ≤ W →
          ∀ (s s' : CatalyticMatching.Impl.St R) (t : ℕ)
            (ŝ : CatalyticMatching.Impl.St (R + (E + 2))),
            CatalyticNC2.VRel w W s ŝ → s.ih ≤ y.length + 1 →
            CatalyticMatching.Impl.Exec y W P s s' t →
            ∃ (ŝ' : CatalyticMatching.Impl.St (R + (E + 2))) (t' : ℕ),
              CatalyticMatching.Impl.Exec w W P' ŝ ŝ' t' ∧ CatalyticNC2.VRel w W s' ŝ' ∧
              t' ≤ (w.length + 2) ^ q * (t + 1) := by sorry

end CatalyticLib
