-- Prove2me | Theorems.hex_45.hex_52.Thm_StudentTeacher976_Adaptivity_native_query_state_transducer_certificate
-- name    : StudentTeacher976.Adaptivity.native_query_state_transducer_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:13:35.971862+00:00
-- url     : https://prove2.me/theorems/45522754-bcfe-5911-abe4-43fa41e43d79
-- title:
--   Actual-query-sensitive oracle transducer certificates
-- statement:
--   Fix a finite oracle machine $M$ and a polynomial deadline $p$. There exist pure polynomial-time word programs $Q,D,U$ and a pure polynomial-time Boolean program $C$. On an input $\langle x,1^t,a\rangle$, both the query $Q$ and query-state flag $C$ depend only on the prefix $a_{<t}$.
--
--   For every Boolean oracle $O$ and input $x$, a fully coherent answer word of exactly $p(|x|)$ bits exists. More generally, let any word $a$ satisfy consistency only at positions marked as actual calls:
--
--   $$t<p(|x|),\quad C(\langle x,1^t,a\rangle)=1
--   \quad\Longrightarrow\quad
--   a_t=O\bigl(Q(\langle x,1^t,a\rangle)\bigr).$$
--
--   Then the two deadline readouts are exact:
--
--   $$D(\langle x,a\rangle)=[\operatorname{result}(M^O,x,p(|x|)).\operatorname{getD}(0)],\qquad
--   U(\langle x,a\rangle)=\operatorname{output}(M^O,x,p(|x|)).$$
--
--   Moreover, for every $t<p(|x|)$,
--
--   $$C(\langle x,1^t,a\rangle)=1\quad\Longleftrightarrow\quad M^O(x,t)\text{ is in its oracle-query state},$$
--
--   and $Q(\langle x,1^t,a\rangle)$ is exactly the query-tape word of that actual configuration. Thus answers at nonquery machine steps may be arbitrary without affecting either readout.
--
--   This strengthens the clocked transducer transcript interface for use with reply implementations known correct only at actual oracle calls. No computational restriction is placed on $O$, and the original machine need not halt by the deadline.
--
--   **Formalization Note.** There is one slot per machine-clock step, while the Boolean flag identifies the slots that are actual internal oracle calls. These slots are distinct from Student–Teacher rounds and parallel teacher queries. Missing answer positions use false. The deadline result bit is false on both rejection and nonhalting, whereas the work output is the exact deadline word. All helper programs are polynomial time on every raw encoded input.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 (uniform oracle computation of the student), §3.1 pp.20–21, Algorithm1 p.21 (simulation using known witness replies). Derived operational refinement of the native causal transducer certificate: the published finite transition-table semantics consult the oracle only in control state3, so correct answers are required only there. No extra teacher-efficiency or presentation-conversion assumption is inferred.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.native_query_state_transducer_certificate (M : OTM) (p : Polynomial ℕ) :
    ∃ (Q D U : Word → Word) (C : Word → Bool),
      ComputableTidilyInPolyTime Q encBits encBits ∧
      ComputableTidilyInPolyTime D encBits encBits ∧
      ComputableTidilyInPolyTime U encBits encBits ∧
      ComputableTidilyInPolyTime C encBits encBool ∧
      (∀ (x a : Word) (t : ℕ),Q (tup [x,List.replicate t true,a])=
        Q (tup [x,List.replicate t true,a.take t]) ∧
        C (tup [x,List.replicate t true,a])=C (tup [x,List.replicate t true,a.take t])) ∧
      (∀ (O : Oracle) (x : Word),∃ a : Word,a.length=p.eval x.length ∧
        ∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) ∧
      ∀ (O : Oracle) (x a : Word),
        (∀ t<p.eval x.length,C (tup [x,List.replicate t true,a])=true →
          a.getD t false=O (Q (tup [x,List.replicate t true,a]))) →
        D (tup [x,a])=[(M.result O x (p.eval x.length)).getD false] ∧
        U (tup [x,a])=M.output O x (p.eval x.length) ∧
        ∀ t<p.eval x.length,
          (C (tup [x,List.replicate t true,a])=true ↔ (M.runCfg O x t).state=3) ∧
          Q (tup [x,List.replicate t true,a])=OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi := by sorry
