-- Prove2me | solution 1 for MIPRE.Cost.efficient_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-12T16:47:21.349926+00:00
-- url     : https://prove2.me/submissions/4d794118-98d2-4678-b1a4-d6b599d7dd6e

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Cost/Kleene.lean (solution of MIPRE.Cost.efficient_fixed_point);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Theorems.hex_d8.hex_4c.Thm_MIPRE_Cost_Prog_kleeneProg_halts_of
import Theorems.hex_39.hex_a4.Thm_MIPRE_Cost_Prog_kleeneProg_runs
import Theorems.hex_74.hex_42.Thm_MIPRE_Cost_exists_efficient_universal
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time
import Theorems.hex_47.hex_be.Thm_MIPRE_Cost_hardcode_time_rev
import Theorems.hex_56.hex_3c.Thm_MIPRE_Cost_kleeneFix_runs_of

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context; each is used only by proofs. -/
namespace MIPRE.Cost
open Polynomial
theorem hardcode_wellScoped {p : Prog} (hp : p.WellScoped 1) (d : Data) :
    (hardcode p d).WellScoped 1 :=
  ⟨⟨trivial, Nat.zero_lt_one⟩, hp.mono (by omega) _⟩
end MIPRE.Cost

namespace MIPRE.Cost.Prog
open Polynomial
theorem kleeneProg_wellScoped {univ : Prog} (hU : univ.WellScoped 1) (F : PolyTimeFun Prog Prog) :
    (kleeneProg univ F).WellScoped 1 :=
  ⟨by decide, trivial, ⟨by simp [WellScoped], by simp [WellScoped]⟩,
    callVar_wellScoped (by decide) smnProg_wellScoped,
    callVar_wellScoped (by decide) F.closed,
    ⟨by simp [WellScoped], by simp [WellScoped]⟩,
    callVar_wellScoped (by decide) hU⟩
end MIPRE.Cost.Prog

namespace MIPRE.Cost
open Polynomial
theorem kleeneFix_wellScoped (U : UniversalMachine) (F : PolyTimeFun Prog Prog) :
    (kleeneFix U F).WellScoped 1 :=
  hardcode_wellScoped (Prog.kleeneProg_wellScoped U.closed F) _
end MIPRE.Cost

namespace MIPRE.Cost
open Polynomial
/-- The fixed point has the input/output behavior of `F` applied to it. -/
theorem kleeneFix_halts_iff (U : UniversalMachine) (F : PolyTimeFun Prog Prog) (v r : Data) :
    (∃ t, (kleeneFix U F).Runs v r t) ↔ ∃ t, (F (kleeneFix U F)).Runs v r t := by
  have hGw : (Prog.kleeneProg U.univ F).WellScoped 1 := Prog.kleeneProg_wellScoped U.closed F
  constructor
  · rintro ⟨t', h⟩
    obtain ⟨T, -, hT⟩ := hardcode_time_rev hGw h
    exact Prog.kleeneProg_halts_of U F _ hT
  · rintro ⟨t, h⟩
    obtain ⟨T, -, hT⟩ := Prog.kleeneProg_runs U F _ h
    exact ⟨_, hardcode_time hGw hT⟩
end MIPRE.Cost

/-! The uploaded declaration, hoisted to the top level as `solution`. -/
open MIPRE
open MIPRE.Cost
open Polynomial
theorem solution (F : PolyTimeFun Prog Prog) :
    ∃ (e : Prog) (p : Polynomial ℕ),
      e.WellScoped 1 ∧
      (∀ v r, (∃ t, e.Runs v r t) ↔ ∃ t, (F e).Runs v r t) ∧
      ∀ v r t, (F e).Runs v r t → ∃ t' ≤ p.eval (v.size + t), e.Runs v r t' := by
  obtain ⟨U⟩ := exists_efficient_universal
  refine ⟨kleeneFix U F,
    U.bound.comp (X + C (esize (F (kleeneFix U F)))) + C 3 * X + C (kleeneOverhead U F),
    kleeneFix_wellScoped U F, kleeneFix_halts_iff U F, fun v r t h => ?_⟩
  obtain ⟨t', ht', hrun⟩ := kleeneFix_runs_of U F h
  refine ⟨t', ?_, hrun⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C]
  omega
