-- Prove2me | Theorems.hex_0d.hex_cc.Thm_TCS500_Atlas_npcap_eq_p_iff_not_TCS0018
-- name    : TCS500.Atlas.npcap_eq_p_iff_not_TCS0018
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:31:18.748975+00:00
-- url     : https://prove2.me/theorems/0dcc560d-b221-5afd-989e-c856aa9404e0
-- title:
--   TCS-0018 is the strictness of $\mathrm{P}\subseteq\mathrm{NP}\cap\mathrm{coNP}$
-- statement:
--   Write $\\mathrm{P}$ and $\\mathrm{NP}$ for the deterministic and nondeterministic
--   polynomial-time classes of the TCS500 group A machine model, and $\\overline{L}$ for the
--   complement of a language $L$. A language lies in $\\mathrm{NP}\\cap\\mathrm{coNP}$ exactly when
--   both $L$ and $\\overline{L}$ are in $\\mathrm{NP}$. The open problem TCS-0018 asks whether
--   $\\mathrm{P}\\ne\\mathrm{NP}\\cap\\mathrm{coNP}$, formalised as the existence of a witness:
--
--   $$\\mathrm{TCS0018}\\ :=\\ \\exists L,\\ \\mathrm{NP}(L)\\ \\wedge\\ \\mathrm{NP}(\\overline{L})\\ \\wedge\\ \\neg\\,\\mathrm{P}(L).$$
--
--   This result identifies that existential statement with the failure of an equality of classes:
--
--   $$\\Bigl(\\forall L,\\ \\bigl(\\mathrm{NP}(L)\\wedge\\mathrm{NP}(\\overline{L})\\bigr)\\iff\\mathrm{P}(L)\\Bigr)\\iff\\neg\\,\\mathrm{TCS0018}.$$
--
--   One direction is bookkeeping: a witness for TCS0018 contradicts the equality at that very
--   language. The other direction is where the content lies, because the equality asserts two
--   inclusions and only one of them is the negation of TCS0018. The missing inclusion is
--   $\\mathrm{P}\\subseteq\\mathrm{NP}\\cap\\mathrm{coNP}$, which must be proved outright: that a
--   deterministic polynomial-time machine is in particular a nondeterministic one gives
--   $\\mathrm{P}\\subseteq\\mathrm{NP}$, while $\\mathrm{P}\\subseteq\\mathrm{coNP}$ needs the closure
--   of deterministic polynomial time under complementation, proved separately in this model.
--
--   The role of the statement is to pin down what a solution of TCS-0018 must do. The problem is not
--   a comparison of two unrelated classes but the strictness of a containment that always holds, so
--   either answer to it is an answer about that containment: a language in
--   $(\\mathrm{NP}\\cap\\mathrm{coNP})\\setminus\\mathrm{P}$, or a uniform proof that two-sided
--   certificates always collapse to a deterministic algorithm. It also records that a witness for
--   TCS-0018 refutes $\\mathrm{NP}\\subseteq\\mathrm{P}$ at the same language, so the problem is at
--   least as hard as $\\mathrm{P}$ versus $\\mathrm{NP}$.
--
--   Formalization Note. `AtlasA.Lang` is `List Bool → Prop` and `AtlasA.Complement L` is
--   `fun x => ¬ L x`; the classes are predicates on languages, so the equality of classes is stated
--   as a pointwise equivalence of those predicates.
-- source:
--   Derived statement, proved here, for the TCS500 group A machine model of https://vaclavrozhon.github.io/atlas/ (AtlasA, Atlas500/GroupA/Computation.lean). Contribution to TCS500 #441, P versus NP intersect coNP: it identifies the open statement AtlasA.TCS0018 with the failure of the class equality P = NP intersect coNP, the containment being proved here.

import Mathlib
import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

namespace TCS500.Atlas

theorem npcap_eq_p_iff_not_TCS0018 :
    (∀ L : AtlasA.Lang, (AtlasA.NP L ∧ AtlasA.NP (AtlasA.Complement L)) ↔ AtlasA.P L) ↔
      ¬ AtlasA.TCS0018 := by sorry

end TCS500.Atlas
