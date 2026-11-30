-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.strictContactAttainmentFromRationalDelays
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T12:56:14.784135+00:00
-- url     : https://prove2.me/submissions/55f41fb5-7051-4c65-8c85-fdc6f960adf2

import Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Mathlib.Data.ENNReal.Operations
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Strict contact infima with a positive gap inherit attainment from rational delayed infima. -/
theorem solution (C : Set NNReal)
    (hAtt : ∀ q : ℚ≥0,
      let D : WithTop NNReal := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | (q : NNReal) ≤ r ∧ r ∈ C})
      D ≠ ⊤ → D.untopD 0 ∈ C)
    (a : WithTop NNReal) :
    let T : WithTop NNReal := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | a < (r : WithTop NNReal) ∧ r ∈ C})
    a < T → T ≠ ⊤ → T.untopD 0 ∈ C := by
  classical
  dsimp only
  let T : WithTop NNReal := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
    {r | a < (r : WithTop NNReal) ∧ r ∈ C})
  intro hgap hfin
  change a < T at hgap
  change T ≠ ⊤ at hfin
  change T.untopD 0 ∈ C
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hgap.trans_le le_top))
  have hvu : v < u := WithTop.coe_lt_coe.mp (hv.trans_lt hgap |>.trans_eq hu.symm)
  obtain ⟨q,hvq,hqu,_⟩ :=
    AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
      (fun _ : NNReal => (1 : Real)) v u hvu zero_lt_one continuousWithinAt_const
  let D : WithTop NNReal := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
    {r | (q : NNReal) ≤ r ∧ r ∈ C})
  have he : D = T := by
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨r,hr,rfl⟩
      have htr : T ≤ (r : WithTop NNReal) := sInf_le ⟨r,hr,rfl⟩
      have hur : u ≤ r := WithTop.coe_le_coe.mp (hu.trans_le htr)
      exact sInf_le ⟨r,⟨hqu.le.trans hur,hr.2⟩,rfl⟩
    · apply le_sInf
      rintro _ ⟨r,hr,rfl⟩
      exact sInf_le ⟨r,⟨hv.symm.trans_lt (WithTop.coe_lt_coe.mpr (hvq.trans_le hr.1)),hr.2⟩,rfl⟩
  rw [← he]
  exact hAtt q (by change D ≠ ⊤; rw [he]; exact hfin)
