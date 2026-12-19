-- Prove2me | Theorems.hex_48.hex_89.Thm_SelectiveDisclosure_disclosed_initial_segment
-- name    : SelectiveDisclosure.disclosed_initial_segment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:42:50.21855+00:00
-- url     : https://prove2.me/theorems/4889211b-bad0-52df-a851-fa3398632188
-- title:
--   Disclosing an initial segment of the sender history
-- statement:
--   This is a bookkeeping identity for the disclosure stage of the selective-disclosure game.
--
--   A sender history is a list $h_s = (x, y_1, \dots, y_n, z_1, \dots, z_k)$ of experiment–outcome pairs: $x$ is the initial pair and the remaining pairs are the additional experiments, indexed $1, \dots, n+k$ in order. Disclosing an index set $D \subseteq \{1, \dots, n+k\}$ shows the receiver the initial pair followed by the additional pairs whose indices lie in $D$, in their original order. Disclosing exactly the first $n$ additional pairs recovers the initial segment:
--
--   $$
--   \operatorname{disclosed}\bigl((x, y_1, \dots, y_n, z_1, \dots, z_k),\ \{1, \dots, n\}\bigr) = (x, y_1, \dots, y_n).
--   $$
--
--   The identity is used in the construction of off-path beliefs (Appendix G of the source). To support a belief at a receiver set $x :: g$, a designated deviation runs the experiments of $g$, then further experiments, and finally discloses only the positions of $g$. The receiver then observes exactly $x :: g$.
--
--   **Formalization Note** The statement holds for an arbitrary state type, and both the run $g$ and the tail $l$ may be empty.
-- source:
--   Bayesian Persuasion with Selective Disclosure, Appendix G (construction of off-path beliefs: designated deviations disclose exactly the positions of the target set)

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy

namespace SelectiveDisclosure

theorem disclosed_initial_segment {Θ : Type*} (x : Experiment Θ × ℕ) (g l : Hist Θ) :
    disclosed (x :: (g ++ l)) (Finset.Icc 1 g.length) = x :: g := by sorry

end SelectiveDisclosure
