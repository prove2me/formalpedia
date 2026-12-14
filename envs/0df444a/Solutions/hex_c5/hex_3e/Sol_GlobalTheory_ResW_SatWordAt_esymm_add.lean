-- Prove2me | solution 1 for GlobalTheory.ResW.SatWordAt.esymm_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:12:06.93566+00:00
-- url     : https://prove2.me/submissions/514eda99-b0f8-4944-b284-6da8ae25a4af

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorAct
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRestrictionSecondBlock
import Definitions.hex_9a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorConstantTermSum
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSatEqOfIsCT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.ResW GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ResW GlobalTheory.ResW.SatWordAt
open GlobalTheory.LFun Formalism.UG
theorem solution (A B : Multiset ℂ) (j : ℕ) :
    (A + B).esymm j = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal j, A.esymm i.1 * B.esymm i.2 := by
  have e0 : ∀ s : Multiset ℂ, s.esymm 0 = 1 := fun s => by simp [_root_.Multiset.esymm]
  have econs : ∀ (b : ℂ) (s : Multiset ℂ) (k : ℕ),
      (b ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + b * s.esymm k := by
    intro b s k
    simp only [_root_.Multiset.esymm, _root_.Multiset.powersetCard_cons, _root_.Multiset.map_add,
      _root_.Multiset.sum_add, _root_.Multiset.map_map, Function.comp_def, _root_.Multiset.prod_cons,
      _root_.Multiset.sum_map_mul_left]
  have ezero : ∀ k : ℕ, (0 : Multiset ℂ).esymm (k + 1) = 0 := by
    intro k; rw [_root_.Multiset.esymm, _root_.Multiset.powersetCard_eq_empty _ (by simp)]; simp
  induction B using _root_.Multiset.induction_on generalizing j with
  | empty =>
    rw [_root_.add_zero]
    cases j with
    | zero => simp [e0]
    | succ j =>
      rw [_root_.Finset.Nat.sum_antidiagonal_succ']
      simp [e0, ezero]
  | cons b B ih =>
    rw [_root_.Multiset.add_cons]
    cases j with
    | zero => simp [e0]
    | succ j =>
      rw [econs, ih, ih, _root_.Finset.Nat.sum_antidiagonal_succ', _root_.Finset.Nat.sum_antidiagonal_succ']
      simp only [e0, econs, _root_.mul_add, _root_.Finset.sum_add_distrib, _root_.Finset.mul_sum]
      rw [_root_.add_assoc]
      exact congrArg _ (congrArg _ (_root_.Finset.sum_congr rfl fun x _ => by ring))
