-- Prove2me | solution 1 for PositivityTheory.ThKF.Unit.one_data
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:10.053851+00:00
-- url     : https://prove2.me/submissions/d2558ffa-dba4-482c-864c-0e3e2a3b0135

import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Theorems.hex_f1.hex_31.Thm_P2M_PositivityTheory_KReal_combV__7292f298bc33
import Theorems.hex_74.hex_f1.Thm_PositivityTheory_KReal_combV
import Theorems.hex_f5.hex_25.Thm_PositivityTheory_KReal_nm_facts
import Theorems.hex_e1.hex_f7.Thm_PositivityTheory_KReal_nontrivial_of_pair
import Theorems.hex_b3.hex_a7.Thm_PositivityTheory_KReal_pair_neg
import Theorems.hex_7f.hex_16.Thm_PositivityTheory_KReal_pair_pos
import Theorems.hex_ae.hex_30.Thm_PositivityTheory_KReal_side_of
import Theorems.hex_09.hex_f0.Thm_PositivityTheory_ThKF_Unit_one_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open PositivityTheory.KReal
theorem solution (D : RealData) (h : D.Hyp) :
    One D.P D.Q D.R D.S ((D.κ : ℂ) / 2) ∧ One D.P' D.Q' D.R D.S (-((D.κ : ℂ) / 2)) := by
  obtain ⟨hn, hm, e1, e2, hP, hQ, hQ', hP'⟩ := nm_facts h
  have c1 : ((D.κ : ℂ) / 2) = (((D.κ : ℚ) / 2 : ℚ) : ℂ) := by push_cast; rfl
  have c2 : (-((D.κ : ℂ) / 2)) = ((-((D.κ : ℚ) / 2) : ℚ) : ℂ) := by push_cast; rfl
  have n1 : Nontrivial (ThV D) :=
    nontrivial_of_pair _ _ c1 (c1 ▸ pair_pos hP hQ hn hm _ e1 e2)
  have n2 : Nontrivial (ThV' D) :=
    nontrivial_of_pair _ _ c2 (c2 ▸ pair_neg hQ' hP' hn hm _ (by linarith) (by linarith))
  exact ⟨one_of 0 (side_of ((D.κ : ℂ) / 2) _ _ 0 c1 rfl _ (combV h) n1),
    one_of _ (side_of (-((D.κ : ℂ) / 2)) _ _ _ c2 rfl _ (combV' h) n2)⟩
