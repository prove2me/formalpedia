-- Prove2me | Theorems.hex_01.hex_1d.Thm_MIPRE_Cost_Prog_wrapCore_hasPolyCost
-- name    : MIPRE.Cost.Prog.wrapCore_hasPolyCost
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-15T19:39:37.776092+00:00
-- url     : https://prove2.me/theorems/011dda82-acb0-4edd-8486-2bd9bc8610e6
-- title:
--   The wrapper decider halts within a polynomially bounded cost on every input
-- statement:
--   Let $U$ be a universal machine of the ambient cost model, $S$ an $\ell$-level sampler and `dec` a program, the decider a string carries. The wrapper `wrapCore U.univ S.prog (encode dec)` is the program that, on an input $(N, x, y, a, b)$, runs `S.prog` on $(N, \mathtt{dimension})$ through `U.univ`, converts the dimension $s(N)$ to unary, compares it with the lengths of $x$ and of $y$ and, if both agree, runs `dec` on the whole input through `U.univ`, rejecting otherwise; it is how the compressibility criterion reads a string as a normal form verifier (blueprint `rem:compression-abstract`, item 1). A program $p$ *has polynomial cost* when there are $C : \mathbb{N} \to \mathbb{N}$ polynomially bounded and $k \in \mathbb{N}$ such that on every index $n$ and every datum $d$, well formed or not, $p$ halts on $(\mathrm{encode}\ n, d)$ within cost $C(n)(|d|+1)^k$. Theorem: if `S.prog` has polynomial cost, `S.dim` is polynomially bounded and `dec` has polynomial cost, then the wrapper has polynomial cost:
--
--   $$ \exists\, C\ k,\ \mathrm{PolyBounded}(C) \;\wedge\; \forall n\ d,\ \exists\, r\ t,\ t \le C(n)\,(|d|+1)^k \;\wedge\; \mathtt{wrapCore}\ U.\mathrm{univ}\ S.\mathrm{prog}\ (\mathrm{encode}\ dec)\ \text{ runs on } (\mathrm{encode}\ n,\ d) \text{ to } r \text{ in cost } t . $$
--
--   This is what inhabits `Verifier.IsBounded` for the verifier a string denotes (`Verifier.ofSamplerDecider_isBounded`), and so what makes the classes of descriptions `classA`, `classB` of the criterion inhabited at all. The bound is on arbitrary data because `Decider.TimeBoundAt` quantifies over every input at an index, not only over question pairs.
--
--   **Formalization Note** `Prog.HasPolyCost p := ∃ (C : ℕ → ℕ) (k : ℕ), PolyBounded C ∧ ∀ (n : ℕ) (d : Data), ∃ r t, t ≤ C n * (d.size + 1) ^ k ∧ p.Runs (.cons (encode n) d) r t`, where `Prog.Runs v r t` is the timed big-step semantics of the ambient model and `Data.size` the number of nodes. The decider enters as the datum `encode dec`, run through the universal machine. The three hypotheses are exactly `hS : S.prog.HasPolyCost`, `hdim : PolyBounded S.dim` and `hdec : dec.HasPolyCost`; for a sampler of a `GapCompression` all three come from its fields through `CL.Sampler.hasPolyCost_of_timeBound`. The section variables `U : UniversalMachine`, `S : CL.Sampler ℓ`, `dec : Prog` are explicit and `ℓ` is implicit. Namespace `MIPRE.Cost.Prog`, module `MIPRE.Foundations.Halting.WrapperCost`.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Halting/WrapperCost.lean#L455-L486

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_74.hex_ed.Def_MIPRE_Foundations_Halting_Freeze
import Definitions.hex_ac.hex_3b.Def_MIPRE_Foundations_Halting_Classes
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_72.hex_40.Def_MIPRE_Foundations_Halting_Wrapper
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open MIPRE.Cost.Data
variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (dec : Prog)

theorem MIPRE.Cost.Prog.wrapCore_hasPolyCost (hS : S.prog.HasPolyCost) (hdim : PolyBounded S.dim)
    (hdec : dec.HasPolyCost) : (wrapCore U.univ S.prog (encode dec)).HasPolyCost := by sorry
