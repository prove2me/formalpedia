-- Prove2me | Theorems.hex_14.hex_e0.Thm_StudentTeacher976_Adaptivity_parallel_two_round_strategy_yields_conditional_list_certificates
-- name    : StudentTeacher976.Adaptivity.parallel_two_round_strategy_yields_conditional_list_certificates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:01:28.547204+00:00
-- url     : https://prove2.me/theorems/14e0b8f4-7ee7-594f-9a53-22e41df5e7b5
-- title:
--   Parallel two-round strategies yield conditional certificates for valid batches
-- statement:
--   Let $P$ be a level-$i$ refutable presentation of $R$, let $q$ be a polynomial-time query-count function, and let $f$ be a uniform student winning the two-round game with that parallel budget. Assume that at each of rounds zero and one, every legal preceding history leads to exactly the prescribed number of candidates. Write $Q(x)=q(\max\{|x|,1\})$. There exist a polynomial $c$, a uniform oracle word function $D$, and an efficient predicate $V$ with
--
--   $$D(x)=\langle f(x,0,\varnothing)\rangle,$$
--
--   such that, for every batch $B$ and every word $z$,
--
--   $$V(x,\langle B\rangle,z)\Longrightarrow |B|=Q(x)\ \land\ \exists j<Q(x)\;R(x,B_j),$$
--
--   and
--
--   $$\bigl[\forall j<Q(x)\;\neg R(x,f(x,0,\varnothing)_j)\bigr]\Longrightarrow\exists B\;\exists z\in\{0,1\}^{c(|x|)}\;V(x,\langle B\rangle,z).$$
--
--   Here $D\in\mathrm{FP}^{\Sigma_i^p}$ and the canonical triple language of $V$ belongs to $\Delta_{i+1}^p$. The certificate describes a whole simultaneous batch of first-round refutations. Its acceptance guarantees a valid answer somewhere in the second batch. No procedure for selecting that valid position is asserted.
--
--   Only uniformity, the two legal-prefix candidate counts, and winning are assumed about the student. The full StudentShape answer-length and terminal-rejection clauses are unnecessary. Resources are evaluated at the raw input length, exact original refutation widths are retained inside the encoded certificate, and empty inputs and zero widths are included. Batch positions use the game's empty-word default for missing entries.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7, universal-history formula specialized to two rounds with arbitrary polynomial-time parallel query counts; Definition1.1 p6 exact refutation-length convention. Derived conditional list-certificate extraction, with the source candidate-count requirement explicit and raw input lengths preserved.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.parallel_two_round_strategy_yields_conditional_list_certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f) :
    ∃ (c : Polynomial ℕ) (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i ∧
      (∀ x,D x=tup (f x 0 [])) ∧
      (∀ (x : Word) (B : List Word) (z : Word),V x (tup B) z →
        B.length=resource q x.length ∧ ∃ j,j<resource q x.length ∧ R x (B.getD j [])) ∧
      (∀ x,(∀ j,j<resource q x.length → ¬R x ((f x 0 []).getD j [])) →
        ∃ (B : List Word) (z : Word),z.length=c.eval x.length ∧ V x (tup B) z) := by sorry
