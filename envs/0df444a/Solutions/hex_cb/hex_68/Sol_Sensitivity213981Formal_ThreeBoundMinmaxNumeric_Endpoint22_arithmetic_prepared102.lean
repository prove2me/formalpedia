-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.arithmetic_prepared102
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T02:05:57.452159+00:00
-- url     : https://prove2.me/submissions/55f34e38-bb10-4d62-a1cc-22daec9f9a03

import Definitions.hex_ed.hex_a3.Def_Sensitivity213981Formal_Endpoint22AnnotatedData
import Definitions.hex_50.hex_0f.Def_Sensitivity213981Formal_Endpoint22AnnotatedData011
import Definitions.hex_28.hex_6d.Def_Sensitivity213981Formal_Endpoint22AnnotatedData028
import Definitions.hex_e5.hex_c9.Def_Sensitivity213981Formal_Endpoint22AnnotatedData041
import Definitions.hex_58.hex_0c.Def_Sensitivity213981Formal_Endpoint22AnnotatedData046
import Definitions.hex_56.hex_ff.Def_Sensitivity213981Formal_Endpoint22AnnotatedData059
import Definitions.hex_4c.hex_f3.Def_Sensitivity213981Formal_Endpoint22AnnotatedData068
import Definitions.hex_e3.hex_1b.Def_Sensitivity213981Formal_Endpoint22AnnotatedData072
import Definitions.hex_0c.hex_7a.Def_Sensitivity213981Formal_Endpoint22AnnotatedData087
import Definitions.hex_e9.hex_07.Def_Sensitivity213981Formal_Endpoint22AnnotatedData089
import Definitions.hex_35.hex_4c.Def_Sensitivity213981Formal_Endpoint22AnnotatedData091
import Definitions.hex_7a.hex_67.Def_Sensitivity213981Formal_Endpoint22AnnotatedData092
import Definitions.hex_fb.hex_c2.Def_Sensitivity213981Formal_Endpoint22DenyData
import Definitions.hex_2e.hex_cd.Def_Sensitivity213981Formal_Endpoint22EnvelopeData
import Definitions.hex_96.hex_22.Def_Sensitivity213981Formal_Endpoint22FastTree
import Definitions.hex_a0.hex_4f.Def_Sensitivity213981Formal_Endpoint22StrictTree
import Definitions.hex_c6.hex_30.Def_Sensitivity213981Formal_Endpoint22VariableCacheData1100
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_93.hex_54.Def_Sensitivity213981Formal_RankBlockedBits
import Definitions.hex_85.hex_e5.Def_Sensitivity213981Formal_RankCoefficientDominance
import Definitions.hex_4a.hex_69.Def_Sensitivity213981Formal_RankFusedTree
import Definitions.hex_6d.hex_4d.Def_Sensitivity213981Formal_RankPackedStrictCache
import Definitions.hex_55.hex_4a.Def_Sensitivity213981Formal_UploadAnnotationBatch000
import Definitions.hex_49.hex_2f.Def_Sensitivity213981Formal_UploadAnnotationBatch001
import Definitions.hex_94.hex_11.Def_Sensitivity213981Formal_UploadAnnotationBatch002
import Definitions.hex_d4.hex_f8.Def_Sensitivity213981Formal_UploadAnnotationBatch004
import Definitions.hex_8b.hex_d4.Def_Sensitivity213981Formal_UploadAnnotationBatch005
import Definitions.hex_00.hex_39.Def_Sensitivity213981Formal_UploadAnnotationBatch006
import Definitions.hex_7e.hex_a1.Def_Sensitivity213981Formal_UploadAnnotationBatch008
import Definitions.hex_dc.hex_58.Def_Sensitivity213981Formal_UploadAnnotationBatch009
import Definitions.hex_f1.hex_ad.Def_Sensitivity213981Formal_UploadAnnotationBatch010
import Definitions.hex_8f.hex_cd.Def_Sensitivity213981Formal_UploadAnnotationBatch011
import Definitions.hex_c1.hex_d3.Def_Sensitivity213981Formal_UploadAnnotationBatch012
import Definitions.hex_ca.hex_95.Def_Sensitivity213981Formal_UploadAnnotationBatch013
import Definitions.hex_e7.hex_e3.Def_Sensitivity213981Formal_UploadAnnotationBatch014
import Definitions.hex_98.hex_d4.Def_Sensitivity213981Formal_UploadAnnotationBatch015
import Definitions.hex_4e.hex_9c.Def_Sensitivity213981Formal_UploadAnnotationBatch016
import Definitions.hex_c6.hex_52.Def_Sensitivity213981Formal_UploadAnnotationBatch017
import Definitions.hex_38.hex_a9.Def_Sensitivity213981Formal_UploadAnnotationBatch018
import Definitions.hex_7c.hex_fc.Def_Sensitivity213981Formal_UploadAnnotationBatch019
import Definitions.hex_90.hex_c6.Def_Sensitivity213981Formal_UploadAnnotationBatch020
import Definitions.hex_c2.hex_54.Def_Sensitivity213981Formal_UploadAnnotationBatch021
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_24.hex_f4.Thm_Sensitivity213981Formal_ThreeBoundEndpoint22Packed_Tree_packedCheck_eq
import Theorems.hex_e7.hex_e7.Thm_Sensitivity213981Formal_ThreeBoundEndpoint22Records_annotated_statics_checked
import Theorems.hex_db.hex_ff.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_fast102
import Theorems.hex_1e.hex_31.Thm_Sensitivity213981Formal_ThreeBoundRankAnnotated_fusedCodePreparedCheck_eq


namespace Sensitivity213981Formal
section
/- A single bit intersection implements the finite common-kind rejection test. -/

set_option autoImplicit false
namespace ThreeBoundRankAnnotated

theorem and_single_bit (n i : ℕ) : n &&& 2^i=(n.testBit i).toNat*2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  obtain rfl | hij := Decidable.eq_or_ne i j <;> cases h : n.testBit i
  · simp [h]
  · simp [h]
  · simp [Nat.testBit_two_pow_of_ne hij]
  · simp [Nat.testBit_two_pow_of_ne hij]



theorem deniedFrom_check (mask : Array Bool) (ks : List (Fin 11)) (bits : ℕ) :
    decide (bits &&& deniedFrom mask ks≠0)=
      ks.any (fun k => bits.testBit (4*k.val) && !(mask.getD k.val false)) := by
  induction ks with
  | nil => simp only [deniedFrom,Nat.and_zero,ne_self_iff_false,decide_false,List.any_nil]
  | cons k ks ih =>
      simp only [deniedFrom,List.any_cons,Nat.and_or_distrib_left]
      cases hm : mask.getD k.val false with
      | true =>
          simpa only [hm,if_true,Nat.and_zero,Nat.zero_or,Bool.not_true,Bool.and_false,Bool.false_or] using ih
      | false =>
          simp only [hm,Bool.false_eq_true,if_false,Bool.not_false,Bool.and_true]
          cases hb : bits.testBit (4*k.val) with
          | false =>
              simpa only [and_single_bit,hb,Bool.toNat_false,Nat.zero_mul,Nat.zero_or,Bool.false_or] using ih
          | true =>
              simp only [and_single_bit,hb,Bool.toNat_true,Nat.one_mul,Bool.true_or]
              apply decide_eq_true
              intro hz
              have hp := (Nat.or_eq_zero_iff.mp hz).1
              exact (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hp





theorem blockedFast_eq (mask : Array Bool) (deny bits : ℕ) (h : deny=denied mask) :
    blockedFast deny bits=blocked mask bits := by
  subst deny
  exact deniedFrom_check mask (List.finRange 11) bits

end ThreeBoundRankAnnotated


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
namespace ThreeBoundMinmaxNumeric.Endpoint22
open ThreeBoundRankAnnotated

































































































































theorem denied_checked102 : deny102=denied mask102:=by decide +kernel


























































































































end ThreeBoundMinmaxNumeric.Endpoint22

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
namespace ThreeBoundRankAnnotated
open ThreeBoundRankCached



theorem Tree.fusedCheck_eq (mask : Array Bool) (q : ℕ) (pre : ℕ → PreparedValues)
    (values : CostValues) (bound : ℕ) (t : Tree) :
    t.fusedCheck mask q pre values bound=t.preparedCheck mask q pre values bound := by
  induction t with
  | leaf bits key code => simp only [Tree.fusedCheck,Tree.preparedCheck,fusedCodePreparedCheck_eq]
  | branch bits pivot left right hl hr => simp only [Tree.fusedCheck,Tree.preparedCheck,hl,hr]





end ThreeBoundRankAnnotated


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ThreeBoundEndpoint22Packed
open ThreeBoundRankCached ThreeBoundRankAnnotated



theorem Tree.fastCheck_eq (mask : Array Bool) (deny : ℕ) (hd : deny=denied mask)
    (q : ℕ) (values : CostValues) (bound : ℕ) (t : ThreeBoundRankAnnotated.Tree) :
    Tree.fastCheck deny q values bound t=Tree.packedCheck mask q values bound t := by
  induction t with
  | leaf bits key code => simp only [Tree.fastCheck,Tree.packedCheck,blockedFast_eq mask deny _ hd]
  | branch bits pivot left right hl hr =>
      simp only [Tree.fastCheck,Tree.packedCheck,blockedFast_eq mask deny _ hd,hl,hr]





end ThreeBoundEndpoint22Packed


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundMinmaxNumeric.Endpoint22
open ThreeBoundEndpoint22Records ThreeBoundRankAnnotated


theorem arithmetic_prepared102 : annotated.preparedCheck mask102 3 (prepared keyCodes.get convertedValues 3) values102 bound102=true := by
  have h:=arithmetic_fast102
  rw [ThreeBoundEndpoint22Packed.Tree.fastCheck_eq mask102 deny102 denied_checked102] at h
  rw [ThreeBoundEndpoint22Packed.Tree.packedCheck_eq mask102 (⟨3,by decide⟩ : Fin 4)
    values102 bound102 annotated annotated_statics_checked] at h
  simpa only [ThreeBoundRankAnnotated.Tree.fusedCheck_eq] using h
end ThreeBoundMinmaxNumeric.Endpoint22


end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRankAnnotated.Tree.preparedCheck
    Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.mask102
    (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
    (Sensitivity213981Formal.ThreeBoundRankAnnotated.prepared
      (Sensitivity213981Formal.ThreeBoundNumeric.NatTable.get
        Sensitivity213981Formal.ThreeBoundEndpoint22Records.keyCodes)
      Sensitivity213981Formal.ThreeBoundEndpoint22Records.convertedValues
      (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
    Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.values102
    Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.bound102
    Sensitivity213981Formal.ThreeBoundEndpoint22Records.annotated)
  Bool.true := @Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.arithmetic_prepared102
