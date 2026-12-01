-- Prove2me | Theorems.hex_35.hex_fe.Thm_StudentTeacher976_Adaptivity_uniform_causal_history_presentation_transfer
-- name    : StudentTeacher976.Adaptivity.uniform_causal_history_presentation_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:04:36.269161+00:00
-- url     : https://prove2.me/theorems/35feab2e-2326-5518-8756-a7d71558b554
-- title:
--   Uniform games transfer along causal reply-history maps
-- statement:
--   Let $P,Q$ be faithful level-$i$ presentations of the same total search relation, and fix round and query functions $r,q$. Suppose $g$ is a uniform, correctly shaped winning $Q$ student for these budgets. Let $E_x(t,H)$ be a map from reply histories to reply histories, computed on the encoded interface by one globally clocked $\mathrm{FP}^{\Sigma_i^p}$ program. Assume:
--
--   1. Every legal $P$ prefix of length $t$ up to the round budget maps to a legal $Q$ prefix of the same length and query count.
--   2. For every complete legal $P$ history $H$ and earlier round $t$, prefixes agree:
--
--   $$E_x(r,H)\mathbin{\upharpoonright}t=E_x(t,H\mathbin{\upharpoonright}t).$$
--
--   3. On any such complete history and round, if a query in $g$'s batch passes the $Q$ test against the corresponding reply in the converted history, then some query in that same batch passes the $P$ test against the corresponding original reply. The successful indices may differ.
--
--   Then
--
--   $$\exists f\quad f\text{ is a uniform, correctly shaped winning }P\text{ student with budgets }(r,q).$$
--
--   The map $E$ and all three properties are explicit hypotheses. This is a causal simulation interface, allowing conversion to depend on previous replies and treating an entire parallel batch rather than translating each candidate separately. It does not infer a converter from equality of the underlying relation. No additional polynomial-time hypothesis on $r$ or $q$ is needed once the globally efficient history map is supplied.
--
--   **Formalization Note.** Effective resources at the empty input use the length-one values. The uniform history-map interface uses the same one-based unary round encoding as students; legal history lengths and query indices are internally zero based.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7 (universal complete reply histories and causal uniform students), §3.1 Algorithm1 p.21 (simulation using previous replies). Derived same-budget operational transport lemma with an explicit efficient prefix-preserving history map and batch acceptance implication. Related explicit move-reduction formulation: Neil Thapen, Higher complexity search problems for bounded arithmetic and a formalized no-gap theorem (2011), https://users.math.cas.cz/~thapen/collapse.pdf, Definition3 pp.4–5. No semantic presentation-conversion existence theorem is assumed.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_history_presentation_transfer {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ)
    (E : Word → ℕ → List (List Word) → List (List Word))
    (heff : ∃ A : Word → Word,InFP i A ∧ ∀ x t H,
      A (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup ((E x t H).map tup))
    (hlegal : ∀ x t H,t ≤ resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (Q.refutationLength.eval x.length) (E x t H))
    (hprefix : ∀ x H,
      HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H →
      ∀ t,t < resource r x.length →
        (E x (resource r x.length) H).take t=E x t (H.take t))
    (g : Student) (hg : UniformStudent i g) (hshape : StudentShape Q r q g)
    (htransport : ∀ x H,
      HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H →
      ∀ t,t < resource r x.length → ∀ j,j < resource q x.length →
        Q.test x ((g x t (E x t (H.take t))).getD j [])
          (((E x (resource r x.length) H).getD t []).getD j []) →
        ∃ k,k < resource q x.length ∧
          P.test x ((g x t (E x t (H.take t))).getD k []) ((H.getD t []).getD k []))
    (hwin : StudentWins Q r q g) :
    ∃ f : Student,UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f := by sorry
