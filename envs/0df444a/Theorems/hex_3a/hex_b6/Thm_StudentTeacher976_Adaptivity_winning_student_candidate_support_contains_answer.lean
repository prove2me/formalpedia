-- Prove2me | Theorems.hex_3a.hex_b6.Thm_StudentTeacher976_Adaptivity_winning_student_candidate_support_contains_answer
-- name    : StudentTeacher976.Adaptivity.winning_student_candidate_support_contains_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:57:51.849165+00:00
-- url     : https://prove2.me/theorems/3ab69430-4f7e-5618-85e7-e5c73ee57cc6
-- title:
--   A finite support of a winning student contains a genuine answer
-- statement:
--   Let $P$ be a faithful refutable presentation of a relation $R$, and let $f$ be a shaped winning student with round and query functions $r,q$. Fix an input $x$ and a finite list $C$ of possible answers. Suppose $C$ covers every candidate the student can produce at every permitted round on every legal preceding history:
--
--   $$\forall t<r(\max\{1,|x|\})\ \forall H\text{ legal of length }t\quad f(x,t,H)\subseteq C.$$
--
--   Then
--
--   $$\exists y\in C\quad R(x,y).$$
--
--   The student may be fully adaptive. Histories are legal exactly when their batch counts, query counts and certificate lengths have the prescribed values; no honesty or computational restriction is imposed on the teacher. Neither $C$ nor the hypothetical refutations need be computable, and no bound on the size of $C$ is asserted. No uniformity or polynomial-time assumption on the student or resource functions is needed for this semantic implication.
--
--   This finite-support consequence of Definition1.2 is useful when an independent argument provides an effective small candidate cover. It does not infer such a cover from polynomially many queries along each individual history.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 (faithful exact-width refutations and full universal-history winning), §3.1 p20 (candidate batches under a fixed teacher). Derived adversarial finite candidate-support proposition; it does not identify polynomial per-run query count with the size of support over all histories.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.winning_student_candidate_support_contains_answer {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (x : Word) (C : List Word)
    (hcover : ∀ t H,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      ∀ y∈f x t H,y∈C) :
    ∃ y∈C,R x y := by sorry
