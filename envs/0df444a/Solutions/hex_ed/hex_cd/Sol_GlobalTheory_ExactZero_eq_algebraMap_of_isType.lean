-- Prove2me | solution 1 for GlobalTheory.ExactZero.eq_algebraMap_of_isType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:20:49.921913+00:00
-- url     : https://prove2.me/submissions/5bc85f16-c6ed-4640-9bb9-dbcddbc9fedb

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfExactTypeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_86.hex_6f.Thm_GlobalTheory_CxForm_bas_empty
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CxForm
open GlobalTheory GlobalTheory.ExactZero
namespace GlobalTheory.ExactZero
theorem _root_.solution {n : ℕ} {a : Alt n} (h : IsType 0 0 a) : ∃ c : ℂ, a = algebraMap ℂ (Alt n) c := by
  refine ⟨(bas n).repr a ∅, (bas n).ext_elem fun S => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, ← bas_empty, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  split_ifs with hS
  · rw [← hS, smul_eq_mul, mul_one]
  · rw [smul_zero]
    by_contra h0
    obtain ⟨h₁, h₂⟩ := h S h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h₁ h₂
    refine hS (Finset.eq_empty_of_forall_notMem fun i hi => ?_).symm
    exact h₂ hi (not_lt.1 (h₁ hi))
end GlobalTheory.ExactZero
