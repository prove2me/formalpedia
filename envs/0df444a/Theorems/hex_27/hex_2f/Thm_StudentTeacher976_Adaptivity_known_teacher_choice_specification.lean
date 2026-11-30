-- Prove2me | Theorems.hex_27.hex_2f.Thm_StudentTeacher976_Adaptivity_known_teacher_choice_specification
-- name    : StudentTeacher976.Adaptivity.known_teacher_choice_specification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:21:46.277824+00:00
-- url     : https://prove2.me/theorems/272f9334-e0ab-514c-ab72-c59fd776ba52
-- title:
--   Complete minimum-index specification of the known-witness teacher
-- statement:
--   Let $W$ be an exact-length witness presentation, $X$ an input tuple, $x$ the omitted target word, $B$ a candidate batch, and $\mathrm{wit}$ a supplied family of witness words. The known-witness teacher routine has the complete operational specification
--
--   $$\operatorname{KnownTeacher}_W(X,x,\mathrm{wit},B)=\operatorname{none}\quad\Longleftrightarrow\quad\text{every coordinate whose word differs from }x\text{ is covered}.$$
--
--   Otherwise it returns exactly the minimum uncovered coordinate $j$ whose word differs from $x$, together with a full tuple containing $\mathrm{wit}(X_j)$ there and correctly sized zero fillers elsewhere. Equivalently, $j$ is a non-target uncovered coordinate and every earlier non-target coordinate is covered. The theorem gives both directions and the full optional reply value. It describes the routine for arbitrary supplied data; correctness of the supplied family is a separate hypothesis when comparing it with the source fixed teacher. This is the response computation used in the known-witness simulation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, known-witness setup and Algorithm1 simulating replies away from the omitted target. Exact operational specification of published knownTeacher, including minimum-index selection and fixed fillers.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceSemantic (knownTeacher)

theorem StudentTeacher976.Adaptivity.known_teacher_choice_specification {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (x : Word) (wit : Word → Word) (B : List (List Word)) :
    (knownTeacher W X x wit B=none ↔ ∀ j<X.length,X.getD j []≠x →
      ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
    ∀ z : TupleReply, knownTeacher W X x wit B=some z ↔
      ∃ j : ℕ,j<X.length ∧ X.getD j []≠x ∧
        (¬ ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
        (∀ h<j,X.getD h []≠x → ∃ Y∈B,ValidWitness W (X.getD h []) (Y.getD h [])) ∧
        z=(j,(List.range X.length).map fun h =>
          if h=j then wit (X.getD j []) else List.replicate (W.length.eval (X.getD h []).length) false) := by sorry
