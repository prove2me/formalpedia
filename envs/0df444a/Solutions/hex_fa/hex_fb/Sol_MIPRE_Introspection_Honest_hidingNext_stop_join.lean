-- Prove2me | solution 1 for MIPRE.Introspection.Honest.hidingNext_stop_join
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T02:54:54.906729+00:00
-- url     : https://prove2.me/submissions/fe39fbeb-f8f1-48f3-ae1b-a0b2bee851fe

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/HonestHidingChecks.lean (solution of MIPRE.Introspection.Honest.hidingNext_stop_join);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem dualReadout_first_supported (P : CL.CLFun F ι ℓ) (x : ι → F) :
    CL.proj (P.factorOfPrefix 0 0) (CLChecks.dualReadout P 0 0 x) =
      CLChecks.dualReadout P 0 0 x := by
  cases P with
  | zero => simp [CLChecks.dualReadout]
  | cons S L next =>
    simp only [CL.CLFun.factorOfPrefix_cons_zero, CLChecks.dualReadout]
    ext i
    by_cases hi : i ∈ S <;> simp [CL.proj_apply, coordinateInsert, hi]
end
end MIPRE.Introspection.Honest

namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]
theorem proj_coordinateInsert_of_subset {S V : Finset ι} (h : S ⊆ V)
    (x : Fin (Fintype.card S) → F) : CL.proj V (coordinateInsert S x) = coordinateInsert S x := by
  funext i
  by_cases hi : i ∈ S
  · simp [CL.proj_apply, coordinateInsert, hi, h hi]
  · simp [CL.proj_apply, coordinateInsert, hi]
end
end MIPRE.Introspection.Honest

namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]
/-- All three stopping-Hide vectors are supported on the active register. -/
theorem stopHideAnswer_supported {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (x : V → F) :
    CL.proj V (stopHideAnswer P V x).1 = (stopHideAnswer P V x).1 ∧
    CL.proj V (stopHideAnswer P V x).2.1 = (stopHideAnswer P V x).2.1 ∧
    CL.proj V (stopHideAnswer P V x).2.2 = (stopHideAnswer P V x).2.2 := by
  have hS : P.factorOfPrefix 0 0 ⊆ V := by
    cases P with
    | zero => simp [CL.CLFun.factorOfPrefix]
    | cons S L next => exact h.1
  refine ⟨by simp [stopHideAnswer, firstHideAnswer], ?_, ?_⟩
  · exact support_mono hS (dualReadout_first_supported P (insertRegister V x))
  · change CL.proj V (CL.proj (P.factorOfPrefix 0 0)ᶜ (insertRegister V x)) =
      CL.proj (P.factorOfPrefix 0 0)ᶜ (insertRegister V x)
    funext i
    by_cases hi : i ∈ V <;> simp [CL.proj_apply, insertRegister, hi]
end
end MIPRE.Introspection.Honest

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.Honest
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem _root_.solution {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (x : ↥(V \ S) → F) :
    CLChecks.hidingNext (.cons S L next) 0 (stopLabel S V (z.2, x))
      (joinHide S (z, stopHideAnswer (next (coordinateInsert S z.1)) (V \ S) x)) := by
  let Q := next (coordinateInsert S z.1)
  let t := insertRegister (V \ S) x
  let d := CLChecks.dualReadout Q 0 0 t
  let T := Q.factorOfPrefix 0 0
  have hQ : Q.SupportedOn (V \ S) := h.2 _
  have hT : T ⊆ V \ S := factorOfPrefix_subset hQ 0 0
  have hd : CL.proj (V \ S) d = d :=
    (stopHideAnswer_supported Q (V \ S) hQ x).2.1
  have hdT : CL.proj T d = d := dualReadout_first_supported Q t
  have hroot := proj_local_add (V := V) z.1 (0 : ι → F) (map_zero _)
  simp only [add_zero] at hroot
  have hp : CLChecks.prefixRegister Q 1 0 = T := by
    change CLChecks.prefixRegister Q 1 0 = Q.factorOfPrefix 0 0
    cases Q <;> simp [CLChecks.prefixRegister]
  have hcomp : (S ∪ T)ᶜ ⊆ Tᶜ := by
    intro i hi
    exact mem_compl.mpr fun ht => (mem_compl.mp hi) (mem_union_right S ht)
  change CLChecks.hidingNext (.cons S L next) 0
    (0, coordinateInsert S z.2, t)
    (coordinateInsert S z.1 + 0, coordinateInsert S z.2 + d, CL.proj Tᶜ t)
  simp only [add_zero, CLChecks.hidingNext, CL.CLFun.outputPrefix_zero]
  refine ⟨True.intro, ?_, ?_, ?_⟩
  · simp only [CLChecks.prefixRegister, hroot.1, hroot.2, union_empty]
    rw [(proj_local_add z.2 d hd).1, proj_coordinateInsert_of_subset (Subset.rfl)]
  · simp only [CLChecks.prefixRegister, hroot.1, hroot.2]
    change CL.proj (S ∪ CLChecks.prefixRegister Q 1 0)ᶜ t =
      CL.proj (S ∪ CLChecks.prefixRegister Q 1 0)ᶜ (CL.proj Tᶜ t)
    rw [hp, CL.proj_proj_of_subset hcomp]
  · simp only [CL.CLFun.factorOfPrefix_cons_succ, CL.CLFun.outputPrefix_cons,
      CLChecks.dualReadout, hroot.1, hroot.2, CL.CLFun.outputPrefix_zero, add_zero]
    change CL.proj T (coordinateInsert S z.2 + d) = d
    rw [proj_tail_local_add hT z.2 d, hdT]
end MIPRE.Introspection.Honest
