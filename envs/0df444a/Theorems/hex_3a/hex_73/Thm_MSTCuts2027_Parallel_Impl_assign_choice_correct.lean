-- Prove2me | Theorems.hex_3a.hex_73.Thm_MSTCuts2027_Parallel_Impl_assign_choice_correct
-- name    : MSTCuts2027.Parallel.Impl.assign_choice_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:21.410877+00:00
-- url     : https://prove2.me/theorems/3a733556-0151-461b-9115-15802f497c6d
-- title:
--   The choice rule of DACAssignMincut is correct
-- statement:
--   Let $F$ be a symmetric real cut function, let $x,w,e$ be distinct vertices, let $C$ be a $(w,e)$-mincut that keeps $x$ on the side of $w$, and let $D$ be an $(x,w)$-mincut. Then
--
--   1. if $\lambda_1(w,e)\le\lambda_1(x,w)$, then $C$ is an $(x,e)$-mincut and $\lambda_1(x,e)=\lambda_1(w,e)$;
--   2. if $\lambda_1(w,e)>\lambda_1(x,w)$, then $D$ is an $(x,e)$-mincut and $\lambda_1(x,e)=\lambda_1(x,w)$.
--
--   This is the step of DACAssignMincut at one node of the recursion tree: the pair $(x,e)$ pruned there receives the mincut pointer and the value of $(w,e)$ or of $(x,w)$, according to the comparison of the stored values.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, DACAssignMincut (printed p. 22), derived from Lemma 4 / Lemma 5

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem assign_choice_correct : ∀ {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (x w e : V) (C D : Finset V), IsSymmetricCutFunction F → x ≠ w → x ≠ e → w ≠ e →
    IsMincut F w e C → (x ∈ C ↔ w ∈ C) → IsMincut F x w D →
    (lam F w e ≤ lam F x w → IsMincut F x e C ∧ lam F x e = lam F w e) ∧
    (¬ lam F w e ≤ lam F x w → IsMincut F x e D ∧ lam F x e = lam F x w) := by sorry

end MSTCuts2027.Parallel.Impl
