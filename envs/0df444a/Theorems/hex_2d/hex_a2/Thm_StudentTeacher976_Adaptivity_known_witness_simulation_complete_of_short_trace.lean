-- Prove2me | Theorems.hex_2d.hex_a2.Thm_StudentTeacher976_Adaptivity_known_witness_simulation_complete_of_short_trace
-- name    : StudentTeacher976.Adaptivity.known_witness_simulation_complete_of_short_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:18:00.020284+00:00
-- url     : https://prove2.me/theorems/2da2e2cd-1bf9-51c1-8e64-7f9654098ddc
-- title:
--   Algorithm 1 completeness from an actual short fixed-teacher execution
-- statement:
--   Fix a bounded witness presentation $W$, any finite tuple of words $X$, a tuple student $f$, query count $q$, and positive budget $b$. Suppose a positive word $x$ occurs in $X$. Let $d$ assign the least valid witness to each word of $X$ other than $x$.
--
--   Assume that the actual fixed least-witness teacher execution stops before the budget and never replies at a coordinate containing $x$:
--
--   $$
--   |\operatorname{Trace}_W(f,q,X;b)|<b,\qquad
--   \forall(j,w)\in\operatorname{Trace}_W(f,q,X;b),\ X_j\ne x.
--   $$
--
--   Then the known-witness recognizer succeeds:
--
--   $$
--   \operatorname{Rec}_W(f,q,X,x,d;b,0,[])=\mathrm{true}.
--   $$
--
--   This is the operational completeness step of Algorithm 1 under an execution-specific stopping assumption. No global winning, student shape, common input length, tuple width, positive query count, or computational uniformity is required. The theorem is semantic; the complexity of the recognizer is established separately.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 fixed least-witness teacher and good pairs; p21 Algorithm1 and completeness argument. Derived execution-specific form of the source witness-recovery step.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer

theorem StudentTeacher976.Adaptivity.known_witness_simulation_complete_of_short_trace {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word→Word) (budget : ℕ)
    (hx : x∈X) (hpos : ∃w,ValidWitness W x w)
    (hshort : (fixedTrace W f q X budget).length<budget)
    (havoid : ∀z∈fixedTrace W f q X budget,X.getD z.1 []≠x)
    (hknown : ∀a∈X,a≠x → leastWitness W a=some (wit a)) :
    recognizes W f q X x wit budget 0 []=true := by sorry
