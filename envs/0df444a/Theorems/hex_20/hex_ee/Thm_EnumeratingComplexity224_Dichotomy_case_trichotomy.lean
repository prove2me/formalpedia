-- Prove2me | Theorems.hex_20.hex_ee.Thm_EnumeratingComplexity224_Dichotomy_case_trichotomy
-- name    : EnumeratingComplexity224.Dichotomy.case_trichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:47.20275+00:00
-- url     : https://prove2.me/theorems/20eea96f-fb80-5824-8687-04e21db02fc6
-- title:
--   Every slow ant is in case (A), (B) or (C)
-- statement:
--   Fix machine codes $m$ (the deterministic machine $M^*$) and $p$ (the randomized machine $P^*$), parameters $k,l\in\mathbb N$, and a random tape $w$. Consider the slow ant $w$ of the process $N$ of §3.1. Then at least one of the following holds:
--
--   1. **(A)** $w$ is released by scattering at infinitely many stages;
--   2. **(B)** from some stage on, $w$ is frozen and never released;
--   3. **(C)** from some stage on, $w$ is free, and is neither released nor collected.
--
--   The proof uses only the alternation of states: scattering applies only to frozen ants and collecting only to free ones, and the frozen flag changes only through these two operations. This trichotomy is the case split used in the proof of Theorem 1 (§3.5).
--
--   **Formalization Note** The cases are the predicates `caseA`, `caseB`, `caseC` of the process definitions, which record release and collecting events per stage.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, §3.1 p.9 (the case analysis (A)/(B)/(C) after Remark 15)

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem case_trichotomy (m p : Machine) (k l : ℕ) (w : Tape) :
    caseA m p k l w ∨ caseB m p k l w ∨ caseC m p k l w := by sorry

end EnumeratingComplexity224.Dichotomy
