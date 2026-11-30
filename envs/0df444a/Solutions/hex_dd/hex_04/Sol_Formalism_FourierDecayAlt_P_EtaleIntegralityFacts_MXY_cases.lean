-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.MXY_cases
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:09:56.146044+00:00
-- url     : https://prove2.me/submissions/e480b1d1-22be-41c1-95e3-9f9eddde1bc1

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_75.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RemainderNormLeStrictUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_db.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeakApproximationGL
import Definitions.hex_89.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
import Definitions.hex_fc.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EtaleIntegralityFacts
import Theorems.hex_6c.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_tri_cases
import Theorems.hex_0f.hex_82.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_MXY_apply
import Theorems.hex_1c.hex_df.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_H_zero_zero
import Theorems.hex_12.hex_8d.Thm_Formalism_FourierDecayAlt_P_WeakApproximationGL_rhs_succ
import Theorems.hex_99.hex_7e.Thm_Formalism_FourierDecayAlt_P_WeakApproximationGL_rhs_zero
import Theorems.hex_01.hex_39.Thm_Formalism_FourierDecayAlt_P_WeakApproximationGL_tri_gt
import Theorems.hex_e4.hex_79.Thm_Formalism_FourierDecayAlt_P_WeakApproximationGL_tri_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
open Formalism.FourierDecayAlt.G Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
theorem _root_.solution (m : ℕ) (i j : Fin (m + 2)) :
    (∀ (D t : ℂ) (p : XY m), MXY m D t p i j = 0) ∨ (∀ (D t : ℂ) (p : XY m), MXY m D t p i j = t) ∨
    (∀ (D t : ℂ) (p : XY m), MXY m D t p i j = rhoXY m D t p) ∨
    (∃ k, ∀ (D t : ℂ) (p : XY m), MXY m D t p i j = p.1 k) ∨
    (∃ e, ∀ (D t : ℂ) (p : XY m), MXY m D t p i j = p.2 e) := by
  simp only [MXY_apply]
  generalize i.rev = a
  induction a using Fin.cases with
  | zero =>
    by_cases hj : j = 0
    · subst hj
      exact Or.inr (Or.inr (Or.inl fun D t p => H_zero_zero m t _ p.1 p.2))
    · have hj' : 0 < j := Fin.pos_of_ne_zero hj
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(0, j), hj'⟩, fun D t p => ?_⟩)))
      rw [WeakApproximationGL.rhs_zero t _ p.1 p.2 hj', WeakApproximationGL.tri_lt p.1 p.2 hj']
  | succ a =>
    simp only [WeakApproximationGL.rhs_succ]
    by_cases hj : (j : ℕ) = a
    · refine Or.inr (Or.inl fun D t p => ?_)
      have h : j < a.succ := by rw [Fin.lt_def, Fin.val_succ]; omega
      rw [if_pos hj, WeakApproximationGL.tri_gt p.1 p.2 h, add_zero]
    · simp only [if_neg hj, zero_add]
      rcases tri_cases m a.succ j with h | ⟨k, h⟩ | ⟨e, h⟩
      · exact Or.inl fun D t p => h p.1 p.2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, fun D t p => h p.1 p.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, fun D t p => h p.1 p.2⟩)))
end Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
