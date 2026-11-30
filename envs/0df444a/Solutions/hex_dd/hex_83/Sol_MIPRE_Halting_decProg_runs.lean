-- Prove2me | solution 1 for MIPRE.Halting.decProg_runs
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-15T21:19:21.078988+00:00
-- url     : https://prove2.me/submissions/fb5e4884-2a25-478b-86fa-00d6530ab424

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/Paper/ClassVerifier.lean (solution of MIPRE.Halting.decProg_runs);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Computability.Halting
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.UnitaryGroup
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
import Definitions.hex_bd.hex_92.Def_MIPRE_Foundations_ValueApprox_RawInt
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_11.hex_6e.Def_MIPRE_Foundations_ValueApprox
import Definitions.hex_f3.hex_eb.Def_MIPRE_Foundations_ValueApprox_Cayley
import Definitions.hex_8e.hex_81.Def_MIPRE_Foundations_ValueApprox_Projective
import Definitions.hex_42.hex_a2.Def_MIPRE_Foundations_ValueApprox_Gaussian
import Definitions.hex_db.hex_b0.Def_MIPRE_Foundations_ValueApprox_Norms
import Definitions.hex_a5.hex_27.Def_MIPRE_Foundations_ValueApprox_Dense
import Definitions.hex_2c.hex_96.Def_MIPRE_Foundations_ValueApprox_Strategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_e1.hex_3c.Def_MIPRE_HaltingGameValue
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_6e.hex_c5.Def_MIPRE_Foundations_ValueApprox_RawStrategy
import Definitions.hex_52.hex_ca.Def_MIPRE_Foundations_ValueApprox_RawSemantics
import Definitions.hex_d9.hex_4b.Def_MIPRE_Foundations_ValueApprox_RawComplete
import Definitions.hex_6e.hex_e8.Def_MIPRE_Foundations_ValueApprox_RawPrimrec
import Definitions.hex_92.hex_c4.Def_MIPRE_Foundations_ValueApprox_RE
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
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable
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
import Definitions.hex_99.hex_d6.Def_MIPRE_Foundations_Halting_Enumerate
import Definitions.hex_cd.hex_25.Def_MIPRE_Foundations_ClassMIPStar
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_58.hex_0b.Def_MIPRE_Foundations_Cost_ManyOne
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_1d.hex_a9.Def_MIPRE_Foundations_Halting_LambdaBound
import Definitions.hex_09.hex_53.Def_MIPRE_Foundations_Halting_Absorb
import Definitions.hex_ce.hex_78.Def_MIPRE_Foundations_Halting_CostBudget
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_13.hex_e8.Def_MIPRE_Foundations_Halting_Semidecider
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost
import Definitions.hex_e5.hex_2b.Def_MIPRE_Foundations_Halting_Strings
import Definitions.hex_f8.hex_66.Def_MIPRE_Foundations_Halting_Reduction
import Definitions.hex_eb.hex_2d.Def_MIPRE_Foundations_Halting_Compressor
import Definitions.hex_54.hex_aa.Def_MIPRE_Foundations_Halting_Paper_TabulateL
import Definitions.hex_99.hex_e9.Def_MIPRE_Foundations_Halting_Paper_Decider
import Definitions.hex_0c.hex_69.Def_MIPRE_Foundations_Halting_Paper_Size
import Definitions.hex_dd.hex_d2.Def_MIPRE_Foundations_Halting_Paper_Cost
import Definitions.hex_e4.hex_fe.Def_MIPRE_Foundations_Halting_Paper_Induction
import Definitions.hex_b4.hex_43.Def_MIPRE_Foundations_Halting_Paper_Stages
import Definitions.hex_d0.hex_b4.Def_MIPRE_Foundations_Halting_Paper_Build
import Definitions.hex_97.hex_89.Def_MIPRE_Foundations_Halting_Paper_Main
import Definitions.hex_ac.hex_74.Def_MIPRE_Foundations_Halting_Paper_ClassVerifier
import Theorems.hex_58.hex_cd.Thm_MIPRE_Halting_D1_apply

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost.Prog
open Polynomial
theorem seq_runs {p q : Prog} (hq : q.WellScoped 1) {x y r : Data} {t₁ t₂ : ℕ}
    (hp : p.Runs x y t₁) (hq' : q.Runs y r t₂) :
    (seq p q).Runs x r (t₁ + (y.size + 1 + t₂ + 1) + 1) :=
  Eval.let_ hp (callVar_eval (env := [y, x]) (i := 0) hq (v := y) (by simp) hq')
end MIPRE.Cost.Prog

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Halting
open Cost Cost.Prog Cost.PolyTimeFun CL
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
variable (Λ₀ K : ℕ) (R : PolyTimeFun BitStr Prog)
theorem _root_.solution (z x y a b : BitStr) :
    ∃ r t, t ≤ decB G U UT Λ₀ K R (z.length + x.length + y.length + a.length + b.length) ∧
      (decProg G U UT Λ₀ K R).Runs (encode (z, x, y, a, b)) r t := by
  set m := z.length + x.length + y.length + a.length + b.length with hm
  obtain ⟨t₀, ht₀, e₀⟩ := (D1 G U UT Λ₀ K R).computes (z, x, y, a, b)
  rw [D1_apply] at e₀
  have hT : t₀ ≤ TDB G U UT Λ₀ K R m := by
    refine ht₀.trans (polynomial_eval_mono _ ?_)
    have := esize_bitStr_le z; have := esize_bitStr_le x; have := esize_bitStr_le y
    have := esize_bitStr_le a; have := esize_bitStr_le b
    simp only [esize_prod]; omega
  -- the atoms of the wrapped decider's cost
  have hzB1 : esize (R z) ≤ zB G Λ₀ R m := by
    have h1 := R.esize_apply_le z
    have h2 := esize_bitStr_le z
    have h3 := polynomial_eval_mono R.timeBound (show esize z ≤ 4 * m + 1 by omega)
    unfold zB; omega
  have hzB2 : C G ≤ zB G Λ₀ R m := by unfold zB; omega
  have hzB3 : lamz Λ₀ R z ≤ zB G Λ₀ R m := by
    have := lamz_le Λ₀ R z m (by omega)
    unfold zB; omega
  have hzB4 : (encode (x, y, a, b) : Data).size ≤ zB G Λ₀ R m := by
    have := esize_bitStr_le x; have := esize_bitStr_le y
    have := esize_bitStr_le a; have := esize_bitStr_le b
    have e : (encode (x, y, a, b) : Data).size =
      esize x + (esize y + (esize a + esize b + 1) + 1) + 1 := rfl
    unfold zB; omega
  -- the rejecting branch
  have hrej : (D1 G U UT Λ₀ K R).code.Runs (encode (z, x, y, a, b))
      (encode (falseProg, Data.nil)) t₀ → ∃ r t, t ≤ decB G U UT Λ₀ K R m ∧
        (decProg G U UT Λ₀ K R).Runs (encode (z, x, y, a, b)) r t := by
    intro e₁
    have hsz := e₁.size_le
    obtain ⟨tu, htu, hu⟩ := U.time_le falseProg Data.nil (encode false) _
      (Eval.const [Data.nil] (encode false))
    have hu' : U.univ.Runs (encode (falseProg, Data.nil)) (encode false) tu := hu
    refine ⟨encode false, _, ?_, seq_runs U.closed e₁ hu'⟩
    have hsz' : (encode (falseProg, Data.nil) : Data).size = esize falseProg + 1 + 1 := rfl
    have hcc : (encode false : Data).size ≤ constCost := by unfold constCost; omega
    have hu2 := htu.trans (polynomial_eval_mono U.bound
      (show esize falseProg + Data.nil.size + (encode false : Data).size ≤
        TDB G U UT Λ₀ K R m + (WZ G U UT (semL G U) (zB G Λ₀ R m) + constCost) by
          simp only [Data.size_nil]; omega))
    unfold decB; omega
  split_ifs at e₀ with ha hb
  · -- the wrapped decider, through the universal machine
    have hy := e₀.size_le
    obtain ⟨r, tc, htc, hc⟩ := Vhalt_decider_cost G U UT (semL G U) (R z) (lamz Λ₀ R z) (C G)
      (encode (x, y, a, b))
    have hW := htc.trans (wrapCoreCost_le_WZ G U UT (semL G U) (R z) hzB1 hzB2 hzB3 hzB4)
    have hc' : (wdec G U UT Λ₀ R z).Runs (encode (C G, x, y, a, b)) r tc := hc
    obtain ⟨tu, htu, hu⟩ := U.time_le _ _ _ tc hc'
    have hu' : U.univ.Runs (encode (wdec G U UT Λ₀ R z, encode (C G, x, y, a, b))) r tu := hu
    refine ⟨r, _, ?_, seq_runs U.closed e₀ hu'⟩
    have hsz : (encode (wdec G U UT Λ₀ R z, encode (C G, x, y, a, b)) : Data).size =
      esize (wdec G U UT Λ₀ R z) + (encode (C G, x, y, a, b) : Data).size + 1 := rfl
    have hu2 := htu.trans (polynomial_eval_mono U.bound
      (show esize (wdec G U UT Λ₀ R z) + (encode (C G, x, y, a, b) : Data).size + tc ≤
        TDB G U UT Λ₀ K R m + (WZ G U UT (semL G U) (zB G Λ₀ R m) + constCost) by omega))
    unfold decB; omega
  · exact hrej e₀
  · exact hrej e₀
end MIPRE.Halting
