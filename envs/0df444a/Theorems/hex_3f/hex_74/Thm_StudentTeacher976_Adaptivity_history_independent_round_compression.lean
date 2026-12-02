-- Prove2me | Theorems.hex_3f.hex_74.Thm_StudentTeacher976_Adaptivity_history_independent_round_compression
-- name    : StudentTeacher976.Adaptivity.history_independent_round_compression
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:54:04.157673+00:00
-- url     : https://prove2.me/theorems/3f747cd5-36b7-580a-bd71-c8a47c7e22f0
-- title:
--   History-independent rounds compress to one simultaneous batch
-- statement:
--   Let $P$ be any faithful refutable presentation of a total bounded relation $R$ at hierarchy level $i$. Let $r,q$ be polynomial-time numerical resource functions and let $f$ be a uniform shaped winning student for $P$ with budgets $r,q$.
--
--   Assume the student's output is independent of the contents of its legal preceding history. Precisely, for every input $x$, permitted round $t$, and two histories $H,K$ of $t$ batches, each having $q(\max\{1,|x|\})$ replies of the exact certificate width of $P$, suppose
--
--   $$f(x,t,H)=f(x,t,K).$$
--
--   Then, with the same presentation $P$, there exists a uniform shaped winning student with resources
--
--   $$\bigl(1,\ n\longmapsto r(n)q(n)\bigr).$$
--
--   The compressed student outputs in its first round all candidates of the original rounds evaluated on one fixed legal history, and rejects after that round. No validity decider for $R$, restriction on the teacher, or bound beyond the presentation's polynomial certificate width is assumed. Resource positivity is not an additional hypothesis. The empty input uses the original length-one convention.
--
--   This is the direct nonadaptive compression consequence of Definition1.2. History independence is a separate explicit hypothesis; it is not inferred from winning. The conclusion does not compress an arbitrary adaptive student.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (causal simultaneous batches and universal reply histories), §1.2.1 pp6–8 (adaptation versus parallel queries), and §3.1 p20 (normalization within simultaneous candidate batches). Derived nonadaptive round-compression proposition with explicit legal-history independence; no assertion that arbitrary students satisfy it.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.history_independent_round_compression {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (hdep : ∀ x t H K,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) K →
      f x t H=f x t K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P (fun _ => 1) (fun n => r n*q n) g ∧
      StudentWins P (fun _ => 1) (fun n => r n*q n) g := by sorry
