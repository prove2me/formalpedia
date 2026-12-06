-- Prove2me | solution 1 for GlobalTheory.T.latticeSum_of_compactCoefficient_positivity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:49:52.369721+00:00
-- url     : https://prove2.me/submissions/6a080522-d3ce-4242-a0d6-581dc50861fc

import Mathlib
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivityStatement
import Theorems.hex_69.hex_38.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_positive_germ
import Theorems.hex_f6.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_rr_eq_form
import Theorems.hex_c9.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBL_rr_zero_of_not
import Theorems.hex_d5.hex_22.Thm_Formalism_FourierDecayAlt_P_TBBx3_posAt_of_forms
import Theorems.hex_0a.hex_ed.Thm_Formalism_FourierDecayAlt_P_module_form_pos_compact_support
import Theorems.hex_47.hex_20.Thm_Formalism_FourierDecayAlt_P_slice_compact_support_coefficient
import Theorems.hex_cc.hex_bb.Thm_GlobalTheory_LatticeGerm_germAtPD_of_cptCoef
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
namespace GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem latticeSum_of_cptCoef : P5.ThmPActualCpt → ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → KB.CptCoef p.T.base G → (∀ y, 0 < nn y) → TBB.BlockGrowthBound p nn G Y K N := by
  intro hA Wp Wq _ _ _ _ _ _ P p nn G Y K N Cb hCb hG hnn
  refine CutBP.block_growth_bound_of_positive_germ p nn G Y K N ?_ (germAtPD_of_cptCoef hA p hnn hG hCb Y K N)
  refine TBBx3.posAt_of_forms p nn G Y N (fun y => (hnn y).le) ?_
  intro j w h hj hw _
  by_cases hh : D.IsLocPt h j
  · rw [PBL.rr_eq_form p G j hj w h h hh hh]
    exact (Complex.nonneg_iff.1 (module_form_pos_compact_support hA Wp Wq P p j hj w hw.1 _
      (fun e => slice_compact_support_coefficient Wp Wq P p G j hj w h hh hG e))).1
  · rw [PBL.rr_zero_of_not p G j w h h (fun h1 => hh h1.1)]
    simp
end GlobalTheory.LatticeGerm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
set_option maxHeartbeats 1000000
theorem solution : P5.ThmPActualCpt → ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → KB.CptCoef p.T.base G → (∀ y, 0 < nn y) → TBB.BlockGrowthBound p nn G Y K N := by
  first | exact @GlobalTheory.LatticeGerm.latticeSum_of_cptCoef | exact GlobalTheory.LatticeGerm.latticeSum_of_cptCoef | (intros; apply GlobalTheory.LatticeGerm.latticeSum_of_cptCoef <;> assumption)
