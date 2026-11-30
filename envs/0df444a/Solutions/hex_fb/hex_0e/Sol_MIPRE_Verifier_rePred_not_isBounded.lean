-- Prove2me | solution 1 for MIPRE.Verifier.rePred_not_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-15T20:46:11.494175+00:00
-- url     : https://prove2.me/submissions/a51acc80-4cf3-4ad0-9e27-395843f75a81

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/Semidecider.lean (solution of MIPRE.Verifier.rePred_not_isBounded);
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
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression
import Definitions.hex_ce.hex_78.Def_MIPRE_Foundations_Halting_CostBudget
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_13.hex_e8.Def_MIPRE_Foundations_Halting_Semidecider
import Theorems.hex_d0.hex_73.Thm_MIPRE_Cost_Data_encode_natOf
import Theorems.hex_36.hex_c5.Thm_MIPRE_REPred_of_computable_exists
import Theorems.hex_cd.hex_fb.Thm_MIPRE_Verifier_not_isBounded_iff_exists

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost.Machine
open Primrec in
theorem primrec_stepCostEv : Primrec fun q : Data × Data => stepCostEvD q.1 q.2 := by
  have htag : Primrec fun q : Data × Data => Data.unaryToNat q.1.left := primrec_tag.comp fst
  have heq : ∀ n : ℕ, PrimrecPred fun q : Data × Data => Data.unaryToNat q.1.left = n :=
    fun n => PrimrecRel.comp Primrec.eq htag (const n)
  have hle : PrimrecPred fun q : Data × Data => Data.unaryToNat q.1.left ≤ 5 :=
    PrimrecRel.comp Primrec.nat_le htag (const 5)
  have hvar : Primrec fun q : Data × Data =>
      (Data.getList q.2 (Data.unaryToNat q.1.right)).size + 1 :=
    Primrec.succ.comp (Data.primrec_size.comp
      (Data.primrec_getList.comp snd (Data.primrec_unaryToNat.comp (Data.primrec_right.comp fst))))
  exact Primrec.ite (heq 0) hvar (Primrec.ite (heq 5) (const 0) (Primrec.ite hle (const 1)
    (Data.primrec_size.comp (Data.primrec_right.comp fst))))
end MIPRE.Cost.Machine

namespace MIPRE.Cost.Machine
open Primrec in
theorem primrec_stepCostRet : Primrec stepCostRetD := by
  have hnil : PrimrecPred fun d : Data => d = Data.nil :=
    PrimrecRel.comp Primrec.eq Primrec.id (const Data.nil)
  have htag : Primrec fun d : Data => Data.unaryToNat d.left.left :=
    Data.primrec_unaryToNat.comp (Data.primrec_left.comp Data.primrec_left)
  have heq : PrimrecPred fun d : Data => Data.unaryToNat d.left.left = 3 :=
    PrimrecRel.comp Primrec.eq htag (const 3)
  exact Primrec.ite hnil (const 0) (Primrec.ite heq (const 1) (const 0))
end MIPRE.Cost.Machine

namespace MIPRE.Cost.Machine
open Primrec in
theorem primrec_stepCostD : Primrec stepCostD := by
  have hnil : PrimrecPred fun d : Data => d.left.left = Data.nil :=
    PrimrecRel.comp Primrec.eq (Data.primrec_left.comp Data.primrec_left) (const Data.nil)
  exact Primrec.ite hnil
    (primrec_stepCostEv.comp ((Data.primrec_right.comp Data.primrec_left).pair
      (Data.primrec_left.comp Data.primrec_right)))
    (primrec_stepCostRet.comp (Data.primrec_right.comp Data.primrec_right))
end MIPRE.Cost.Machine

namespace MIPRE.Cost.Machine
open Primrec in
theorem primrec_costStep : Primrec costStep :=
  (primrec_stepData.comp fst).pair (Primrec.nat_add.comp snd (primrec_stepCostD.comp fst))
end MIPRE.Cost.Machine

namespace MIPRE.Cost.Machine
open Primrec in
theorem primrec_costRun : Primrec fun q : (Data × Data) × ℕ => costRun q.1.1 q.1.2 q.2 := by
  have hinit : Primrec fun q : (Data × Data) × ℕ => ((initData q.1.1 q.1.2 : Data), (0 : ℕ)) :=
    (primrec_initData.comp (fst.comp fst) (snd.comp fst)).pair (const 0)
  exact Primrec.nat_iterate (Primrec.succ.comp (Primrec.nat_mul.comp (const 3) snd)) hinit
    (primrec_costStep.comp snd).to₂
end MIPRE.Cost.Machine

namespace MIPRE.Cost.Machine
open Primrec in
theorem primrec_evalForCostD :
    Primrec fun q : (Data × Data) × ℕ => evalForCostD q.1.1 q.1.2 q.2 := by
  have hcfg : Primrec fun q : (Data × Data) × ℕ => (costRun q.1.1 q.1.2 q.2).1 :=
    fst.comp primrec_costRun
  have hcost : Primrec fun q : (Data × Data) × ℕ => (costRun q.1.1 q.1.2 q.2).2 :=
    snd.comp primrec_costRun
  have hcond : PrimrecPred fun q : (Data × Data) × ℕ =>
      isFinalB (costRun q.1.1 q.1.2 q.2).1 = true ∧ (costRun q.1.1 q.1.2 q.2).2 ≤ q.2 :=
    PrimrecPred.and
      ⟨inferInstance, (primrec_isFinalB.comp hcfg).of_eq fun q => Bool.eq_iff_iff.2 (by simp)⟩
      (PrimrecRel.comp Primrec.nat_le hcost snd)
  exact Primrec.ite hcond (Primrec.option_some.comp (primrec_resultD.comp hcfg)) (const none)
end MIPRE.Cost.Machine

namespace MIPRE.Cost.Machine
theorem primrec_haltsWithinB :
    Primrec fun q : (Data × Data) × ℕ => haltsWithinB q.1.1 q.1.2 q.2 :=
  Primrec.option_isSome.comp primrec_evalForCostD
end MIPRE.Cost.Machine

namespace MIPRE
open Cost
open HaltingGameValue (GameData)
/-- `≤` on naturals as a primitive recursive `Bool`-valued function. `Primrec.nat_le` is a
`PrimrecRel`, which hides the `Decidable` instance behind an existential and so does not
compose with `Computable` arguments; this is the same fact in usable form. -/
theorem Cost.primrec_natLeB : Primrec fun p : ℕ × ℕ => decide (p.1 ≤ p.2) := by
  obtain ⟨_, h⟩ := Primrec.nat_le
  exact h.of_eq fun p => by rw [Bool.eq_iff_iff]; simp
end MIPRE

namespace MIPRE.Verifier
open Cost
open HaltingGameValue (GameData)
variable {ℓ : ℕ} (V : Verifier ℓ)
theorem boundViolationB_iff (lam : ℕ) (w : Data × Data) :
    V.boundViolationB lam w = true ↔ V.BoundViolation lam w := by
  have key : ∀ (p : Prog) (x : Data) (k : ℕ),
      (Machine.haltsWithinB (encode p) x k = false) ↔ ¬ HaltsWithin p x k := fun p x k => by
    rw [← Machine.haltsWithinB_iff, Bool.not_eq_true]
  simp only [boundViolationB, BoundViolation, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, key, or_assoc]
end MIPRE.Verifier

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Verifier
open Cost
open HaltingGameValue (GameData)
theorem _root_.solution {α : Type*} [Primcodable α] {ℓ : ℕ} {V : α → Verifier ℓ}
    (hV : ComputablyPresented V) :
    REPred fun q : α × ℕ => ¬ (V q.1).IsBounded q.2 := by
  -- the pieces of the test, as functions of `((a, lam), w)`
  have ha : Computable fun z : (α × ℕ) × (Data × Data) => z.1.1 :=
    Computable.fst.comp Computable.fst
  have hlam : Computable fun z : (α × ℕ) × (Data × Data) => z.1.2 :=
    Computable.snd.comp Computable.fst
  have hidx : Computable fun z : (α × ℕ) × (Data × Data) => Data.natOf z.2.1 :=
    (Data.primrec_natOf.comp Primrec.fst).to_comp.comp Computable.snd
  have hinp : Computable fun z : (α × ℕ) × (Data × Data) => z.2.2 :=
    (Primrec.snd.to_comp).comp Computable.snd
  have hsize : Computable fun z : (α × ℕ) × (Data × Data) => (V z.1.1).size :=
    Primrec.nat_max.to_comp.comp (Data.primrec_size.to_comp.comp (hV.samplerProg.comp ha))
      (Data.primrec_size.to_comp.comp (hV.deciderProg.comp ha))
  have hdim : Computable fun z : (α × ℕ) × (Data × Data) =>
      (V z.1.1).sampler.dim (Data.natOf z.2.1) := hV.dim.comp (ha.pair hidx)
  have hpow : Computable fun z : (α × ℕ) × (Data × Data) => Data.natOf z.2.1 ^ z.1.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hidx hlam
  have hbudget : Computable fun z : (α × ℕ) × (Data × Data) =>
      boundBudget z.1.2 (Data.natOf z.2.1) z.2.2 :=
    Primrec.nat_mul.to_comp.comp hpow
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
        (Primrec.succ.to_comp.comp ((Data.primrec_size.to_comp).comp hinp)) hlam)
  have hcfg : Computable fun z : (α × ℕ) × (Data × Data) =>
      (Data.cons (encode (Data.natOf z.2.1)) z.2.2 : Data) := by
    refine (Data.primrec_cons.to_comp.comp
      (((Data.primrec_normBin.comp Primrec.fst).to_comp).comp Computable.snd) hinp).of_eq
      fun z => ?_
    rw [Data.encode_natOf]
  have htest : Computable fun z : (α × ℕ) × (Data × Data) =>
      (V z.1.1).boundViolationB z.1.2 z.2 := by
    have hS : Computable fun z : (α × ℕ) × (Data × Data) =>
        Machine.haltsWithinB (encode (V z.1.1).sampler.prog)
          (Data.cons (encode (Data.natOf z.2.1)) z.2.2)
          (boundBudget z.1.2 (Data.natOf z.2.1) z.2.2) :=
      Computable.comp (f := fun q : (Data × Data) × ℕ => Machine.haltsWithinB q.1.1 q.1.2 q.2)
        (g := fun z : (α × ℕ) × (Data × Data) =>
          (((encode (V z.1.1).sampler.prog : Data),
            (Data.cons (encode (Data.natOf z.2.1)) z.2.2 : Data)),
            boundBudget z.1.2 (Data.natOf z.2.1) z.2.2))
        Machine.primrec_haltsWithinB.to_comp
        (((hV.samplerProg.comp ha).pair hcfg).pair hbudget)
    have hD : Computable fun z : (α × ℕ) × (Data × Data) =>
        Machine.haltsWithinB (encode (V z.1.1).decider.prog)
          (Data.cons (encode (Data.natOf z.2.1)) z.2.2)
          (boundBudget z.1.2 (Data.natOf z.2.1) z.2.2) :=
      Computable.comp (f := fun q : (Data × Data) × ℕ => Machine.haltsWithinB q.1.1 q.1.2 q.2)
        (g := fun z : (α × ℕ) × (Data × Data) =>
          (((encode (V z.1.1).decider.prog : Data),
            (Data.cons (encode (Data.natOf z.2.1)) z.2.2 : Data)),
            boundBudget z.1.2 (Data.natOf z.2.1) z.2.2))
        Machine.primrec_haltsWithinB.to_comp
        (((hV.deciderProg.comp ha).pair hcfg).pair hbudget)
    have hle1 : Computable fun z : (α × ℕ) × (Data × Data) => decide ((V z.1.1).size ≤ z.1.2) :=
      Cost.primrec_natLeB.to_comp.comp (hsize.pair hlam)
    have hle2 : Computable fun z : (α × ℕ) × (Data × Data) =>
        decide (2 ≤ Data.natOf z.2.1) :=
      (Cost.primrec_natLeB.comp ((Primrec.const 2).pair
        (Data.primrec_natOf.comp Primrec.fst))).to_comp.comp Computable.snd
    have hle3 : Computable fun z : (α × ℕ) × (Data × Data) =>
        decide ((V z.1.1).sampler.dim (Data.natOf z.2.1) ≤ Data.natOf z.2.1 ^ z.1.2) :=
      Cost.primrec_natLeB.to_comp.comp (hdim.pair hpow)
    unfold boundViolationB
    exact Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hle1)
      (Primrec.and.to_comp.comp hle2
        (Primrec.or.to_comp.comp
          (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hle3)
            (Primrec.not.to_comp.comp hS))
          (Primrec.not.to_comp.comp hD)))
  refine (REPred.of_computable_exists (β := Data × Data)
    (test := fun (q : α × ℕ) (w : Data × Data) => (V q.1).boundViolationB q.2 w)
    htest).of_eq fun q => ?_
  rw [not_isBounded_iff_exists]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, ((V q.1).boundViolationB_iff q.2 w).1 hw⟩,
    fun ⟨w, hw⟩ => ⟨w, ((V q.1).boundViolationB_iff q.2 w).2 hw⟩⟩
end MIPRE.Verifier
