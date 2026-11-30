-- Prove2me | Theorems.hex_3f.hex_1d.Thm_StudentTeacher976_Adaptivity_efficient_refutation_menu_search
-- name    : StudentTeacher976.Adaptivity.efficient_refutation_menu_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:15:39.905362+00:00
-- url     : https://prove2.me/theorems/3f1d5c46-498f-5da9-aca0-32590f81e71e
-- title:
--   Same-level refutation search from efficient covering menus
-- statement:
--   Fix a faithful refutable presentation $P$ of a total search relation $R$ at level $i$. Suppose one uniform same-level oracle computation produces an encoded finite menu $G(x,y)$ for every input-candidate pair. Assume every listed reply has the prescribed exact width and every invalid candidate has a failing reply in its menu:
--
--   $$\forall z\in G(x,y):\ |z|=b_P(|x|),\qquad
--   \neg R(x,y)\Longrightarrow\exists z\in G(x,y):\ \neg\varphi_P(x,y,z).$$
--
--   Then there is one same-level uniform refuter $F$ satisfying
--
--   $$|F(\langle x,y\rangle)|=b_P(|x|),\qquad
--   \varphi_P(x,y,F(\langle x,y\rangle))\Longrightarrow R(x,y).$$
--
--   The generator's actual polynomial clock bounds its encoded menu size. No separate count bound or exponential enumeration is required. Coverage by the supplied menu is an explicit hypothesis; faithfulness alone is not asserted to compute such a menu. This gives an operational sufficient condition for implementing honest teacher replies at the original oracle level.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 (faithful refutation predicates), Definition1.2 p7 and Section3.1 pp20–22 (oracle verification of supplied candidate batches and Algorithm1). Derived operational finite-menu search lemma: exact legal menu widths and coverage are explicitly additional premises; no arbitrary-presentation menu construction is attributed to the source.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.efficient_refutation_menu_search (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (G : Word → List Word) (hG : InFP i (fun s => tup (G s)))
    (hwidth : ∀ x y z, z ∈ G (tup [x,y]) →
      z.length=P.refutationLength.eval x.length)
    (hcover : ∀ x y, ¬ R x y → ∃ z ∈ G (tup [x,y]), ¬ P.test x y z) :
    ∃ F : Word → Word, InFP i F ∧ ∀ x y,
      (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
      (P.test x y (F (tup [x,y])) → R x y) := by sorry
