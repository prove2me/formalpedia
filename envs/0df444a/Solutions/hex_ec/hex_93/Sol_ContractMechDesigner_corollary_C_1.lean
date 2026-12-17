-- Prove2me | solution 1 for ContractMechDesigner.corollary_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:13:18.080213+00:00
-- url     : https://prove2.me/submissions/9567957f-d86c-480a-9598-b061e639197e

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

theorem solution {n m : ℕ} (I : ContractMechDesigner.Instance n m) (t t' : Fin m → ℝ)
    (ht : ContractMechDesigner.IsContract t)
    (ht' : ContractMechDesigner.IsContract t')
    (h : ∀ i, ContractMechDesigner.payment I t i = ContractMechDesigner.payment I t' i) :
    ContractMechDesigner.optMech I t = ContractMechDesigner.optMech I t' ∧
      ContractMechDesigner.principalUtility I t = ContractMechDesigner.principalUtility I t' := by
  open ContractMechDesigner in
  have hmech : optMech I t = optMech I t' := by
    have hL : contractedLaw I t = contractedLaw I t' := by
      funext i; simp only [contractedLaw, h]
    have hP : contractedProfile I t = contractedProfile I t' := by
      funext c i; simp only [contractedProfile, h]
    simp only [optMech, hL, hP, h]
  have hshare : ∀ i, principalShare I t i = principalShare I t' i := by
    intro i
    have e1 : ∀ s : Fin m → ℝ, principalShare I s i = reward I i - payment I s i := by
      intro s
      simp only [principalShare, reward, payment, sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [e1, e1, h]
  refine ⟨hmech, ?_⟩
  simp only [principalUtility, principalUtilityOf, hshare, hmech]
