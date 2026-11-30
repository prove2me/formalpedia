-- Prove2me | Theorems.hex_1c.hex_4b.Thm_MIPRE_Cost_exists_semidecider_of_decode
-- name    : MIPRE.Cost.exists_semidecider_of_decode
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-15T19:38:24.353266+00:00
-- url     : https://prove2.me/theorems/1c4b3cdf-510e-4550-a2ce-e7e0e7bd0ef4
-- title:
--   Recursively enumerable predicates on encoded values are halting sets of closed programs of the cost model
-- statement:
--   Ambient cost model: programs `Prog`, binary-tree data `Data`, the $\mathrm{encode}$ and $\mathrm{decode}$ maps of a `SizedEncoding`; a program is closed (`WellScoped 1`) when it reads no variable but its input, and $S$ halts on $v$ (`Halts S v`) when $S$ run on the single input $v$ halts, at any cost. A predicate $p$ on a `Primcodable` type is recursively enumerable (Mathlib's `REPred p`) when it is the domain of a partial computable function.
--
--   Let $\alpha$ be a type with a `SizedEncoding`, a `Primcodable` instance and a default element (`Inhabited α`), whose decoding is primitive recursive, $\mathrm{Primrec}(d \mapsto \mathrm{decode}_\alpha(d))$, and let $p : \alpha \to \mathrm{Prop}$ be recursively enumerable. Then
--
--   $$ \exists\, S : \mathrm{Prog},\qquad S \text{ is closed} \;\wedge\; \forall a : \alpha,\ \bigl(S \text{ halts on } \mathrm{encode}(a)\bigr) \iff p(a). $$
--
--   The bit-string version `Cost.exists_semidecider` (blueprint `lem:value-lower-approx`) gives such a program on the encodings of bit strings; this lemma extends it to every type whose encoding decodes primitive recursively, in particular to pairs $(x, n)$ of a bit string and a number (`exists_semidecider_prod_nat`), whose encoding $\mathtt{cons}(\mathrm{encode}\ x, \mathrm{encode}\ n)$ is not the encoding of any bit string. Obligation O3 of the halting reduction consumes the equivalence in both directions.
--
--   **Formalization Note**. The theorem is `MIPRE.Cost.exists_semidecider_of_decode`, with implicit `{α : Type*}`, instances `[SizedEncoding α] [Primcodable α] [Inhabited α]`, hypothesis `hdec : Primrec fun d : Data => (decode d : Option α)`, implicit `{p : α → Prop}` and `hp : REPred p`; the conclusion is `∃ S : Prog, S.WellScoped 1 ∧ ∀ a : α, Halts S (encode a) ↔ p a`. `Halts S v` is `∃ r t, Eval [v] S r t`, with no bound on the cost. The instance `Inhabited α` is a hypothesis of the statement, a default element used where the predicate is read back from a bit string; `Primcodable α` is what gives `REPred p` its meaning. The docstring describes the program as `Cost.exists_semidecider`'s with the input serialized by `Prog.serProg` first.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Halting/Semidecide.lean#L75-L104; blueprint lem:semidecide-encoded

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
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
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial

open MIPRE
open MIPRE.Cost

theorem MIPRE.Cost.exists_semidecider_of_decode {α : Type*} [SizedEncoding α] [Primcodable α] [Inhabited α]
    (hdec : Primrec fun d : Data => (decode d : Option α))
    {p : α → Prop} (hp : REPred p) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ a : α, Halts S (encode a) ↔ p a := by sorry
