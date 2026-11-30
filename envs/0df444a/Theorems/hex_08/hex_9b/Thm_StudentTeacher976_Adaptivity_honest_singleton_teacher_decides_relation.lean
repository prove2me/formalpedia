-- Prove2me | Theorems.hex_08.hex_9b.Thm_StudentTeacher976_Adaptivity_honest_singleton_teacher_decides_relation
-- name    : StudentTeacher976.Adaptivity.honest_singleton_teacher_decides_relation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:30:47.779904+00:00
-- url     : https://prove2.me/theorems/089bc82f-94fc-51b9-be9d-87d50c38c285
-- title:
--   An efficient honest singleton teacher makes validity decidable
-- statement:
--   Let $R$ have a level-$i$ refutable search presentation with test $\varphi$ and exact refutation length $b(|x|)$. Suppose a singleton-response function $\tau(x,y)$ has one uniform $\mathrm{FP}^{\Sigma_i^p}$ implementation on encoded pairs. Assume it always has the required length and is honest for every input and candidate:
--
--   $$
--   |\tau(x,y)|=b(|x|),\qquad
--   \varphi(x,y,\tau(x,y))\Longrightarrow R(x,y).
--   $$
--
--   Then the relation graph is decidable at the same deterministic oracle level:
--
--   $$
--   \{\langle x,y\rangle:R(x,y)\}\in\Delta_{i+1}^p.
--   $$
--
--   The hypotheses concern all singleton inputs, rather than only a particular student trajectory. The program and clock are fixed before all encoded inputs. Malformed pair encodings are rejected. No winning student or decision-hardness assumption is needed for this conclusion.
--
--   This supporting lemma makes explicit the validity-deciding consequence of a globally efficient honest teacher. The main adaptivity theorem does not assume such teacher efficiency.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp.6–7: refutation tests, legal lengths and truthful refutations. Operational singleton consequence under the explicitly added efficiency hypothesis; used in the mission uniform honest-teacher selector theorem. §3.1 Algorithm1 p.21 motivates efficient simulation when the required witnesses are supplied. This lemma does not assert that the unrestricted teachers of Theorem1.4 are efficient.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.honest_singleton_teacher_decides_relation (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (refuter : Word → Word → Word)
    (hRefuter : ∃ T : Word → Word,InFP i T ∧ ∀ x y,T (tup [x,y])=refuter x y)
    (hwidth : ∀ x y,(refuter x y).length=P.refutationLength.eval x.length)
    (hsound : ∀ x y,P.test x y (refuter x y) → R x y) :
    {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i := by sorry
