-- Prove2me | Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_function_composition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:21:16.563142+00:00
-- url     : https://prove2.me/theorems/0f18b220-6ecc-454d-88d4-d9ae1b0b4901
-- title:
--   Uniform $\mathrm{FP}^{\Sigma_i^p}$ computations are closed under composition
-- statement:
--   Let $i\ge0$, and let $f$ and $g$ be functions from finite binary words to finite binary words. If both functions have uniform polynomial-time deterministic computations with a fixed oracle language from $\Sigma_i^p$, then their composition does too:
--
--   $$
--   f,g\in\mathrm{FP}^{\Sigma_i^p}
--   \quad\Longrightarrow\quad
--   (x\mapsto g(f(x)))\in\mathrm{FP}^{\Sigma_i^p}.
--   $$
--
--   The two initial computations may use different oracle languages. The conclusion supplies one fixed finite-transition oracle machine, one fixed oracle language at the same hierarchy level, and one polynomial clock chosen before all inputs. It includes the empty word and requires no advice.
--
--   This operational composition property supports the student, teacher-simulation, encoding, and prefix-search algorithms in the mission. In particular, combining independently uniform routines must not introduce a different machine or oracle for each input.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7, uniform FP^{Sigma_i^p} students; §3.1 Algorithm 1 p.21, composition of the student and fixed-teacher simulation; Appendix A pp.39–40, uniform size conversion. Standard computational closure of the fixed oracle-machine model: Gottesman, CMSC858L Spring 2023 Lecture9, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 Definition3 and polynomial-substitution argument p.4. Same-level oracle union uses Arora–Barak, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.2 Definition5.4 printed p.93/PDF5.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_function_composition
    (i : ℕ) (f g : Word → Word) (hf : InFP i f) (hg : InFP i g) :
    InFP i (fun x => g (f x)) := by sorry
