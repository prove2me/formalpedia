-- Prove2me | solution 1 for FamilyGenTest.ec_3_iff_ec_6
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:29:43.707067+00:00
-- url     : https://prove2.me/submissions/92525c1f-0c94-4bcd-9742-eabc188cfbe6

import Definitions.hex_fb.hex_44.Def_FamilyGenTest_Pmax
import Theorems.hex_3d.hex_75.Thm_FamilyGenTest_marginals_alpha
import Theorems.hex_51.hex_00.Thm_FamilyGenTest_ec_1
import Theorems.hex_9a.hex_cb.Thm_FamilyGenTest_ec_2

open FamilyGenTest

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (R : Rewards I) (μ : Prior I) (s : State I) (hs : Feasible μ s) (i : I)
    (hi : s i = none) :
    Qstar R μ s i - stopValue R μ s = gap R μ s i (risk μ s i) ∧
    (stopValue R μ s ≤ Qstar R μ s i ↔
      0 ≤ -rdelta R i * risk μ s i ^ 2
          + (rdelta R i + censoring R i - R.cf i + Phi R μ s i) * risk μ s i
          - R.cs i + Vstar R μ (test s i 0)
          - ∑ l ∈ (untested s).erase i, rbar R l (risk μ s l)) := by
  classical
  obtain ⟨h0, h1, h2⟩ := marginals_alpha μ s hs i hi
  have hm : ∑ γ, marginal μ s i γ = 1 := by
    rw [Fin.sum_univ_three, h0, h1, h2]
    ring
  have hei : i ∈ untested s := by simp [untested, hi]
  have hstop := Finset.sum_erase_add (untested s) (fun l => rbar R l (risk μ s l)) hei
  have he1 := ec_1 R μ s hs i hi
  have he2 := ec_2 R μ s hs i hi
  have hadv : Qstar R μ s i - stopValue R μ s = gap R μ s i (risk μ s i) := by
    unfold Qstar stopValue gap coefB coefC
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hm, one_mul]
    linear_combination he1 + he2 + hstop
  refine ⟨hadv, ?_⟩
  unfold gap coefB coefC at hadv
  constructor <;> intro h <;> linarith
