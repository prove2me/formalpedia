-- Prove2me | Theorems.hex_2b.hex_80.Thm_MixedPB_ejr_plus_k_one_iff_and_antitone
-- name    : MixedPB.ejr_plus_k_one_iff_and_antitone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:52:40.329144+00:00
-- url     : https://prove2.me/theorems/2b8023e6-f0c9-5cae-89db-73e9bb1d7478
-- title:
--   EJR+ up to any k projects: k = 1 case and monotonicity in k and alpha
-- statement:
--   **EJR+ up to any $k$ projects: the case $k=1$ and monotonicity in $k$ and $\alpha$.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B>0$, project costs $c(q)>0$, and approval sets $A_i$. An outcome $P^*$ satisfies *$\alpha$-budget EJR+ up to any $k$ projects* (Definition 8) if for every nonempty group $N'\subseteq N$ and every set $P'\subseteq\bigcap_{i\in N'}A_i\setminus P^*$ with $|P'|=k$, some voter $i\in N'$ has
--
--   $$
--   c(A_i\cap P^*)+c(P')>\alpha\,\frac{|N'|B}{n}.
--   $$
--
--   The remarks following Definition 8 hold.
--
--   1. For $k=1$, this is exactly $\alpha$-budget EJR+ up to any project (Definition 3 applied with budget $\alpha B$ via Definition 6).
--   2. The property becomes weaker for larger $k$ and for smaller $\alpha$: if $k\le k'$ and $\alpha'\le\alpha$, then $\alpha$-budget EJR+ up to any $k$ projects implies $\alpha'$-budget EJR+ up to any $k'$ projects.
--
--   **Formalization Note** Uses `EJRPlusK` and `EJRPlus` from the platform definitions (both with the nonempty-group reading).
-- source:
--   arXiv:2606.23320v2, Section 5, Definition 8 and the remark following it (For k = 1 ... This property becomes weaker for larger values of k, and for smaller values of alpha)

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB

/-- Remarks after Definition 8: `α`-budget EJR+ up to any `1` project is exactly `α`-budget EJR+
up to any project, and `α`-budget EJR+ up to any `k` projects becomes weaker for larger `k`
and for smaller `α`. -/
theorem ejr_plus_k_one_iff_and_antitone {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (k k' : ℕ) (Pstar : Finset P) :
    (EJRPlusK I α 1 Pstar ↔ EJRPlus I α Pstar) ∧
    (k ≤ k' → α' ≤ α → EJRPlusK I α k Pstar → EJRPlusK I α' k' Pstar) := by sorry

end MixedPB
