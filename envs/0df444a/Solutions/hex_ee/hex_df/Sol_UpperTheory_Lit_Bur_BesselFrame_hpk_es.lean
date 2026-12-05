-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BesselFrame.hpk_es
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:29:47.126299+00:00
-- url     : https://prove2.me/submissions/cffc7ac3-22b1-4815-98a5-a0c3ee4eef74

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Theorems.hex_47.hex_0b.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_one
import Theorems.hex_b0.hex_5c.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
variable {m r : ℕ}
open Formalism.QuantumDeterminants
theorem solution (a b : Fin r) : Hpk m r (eI m r a) (esI m r b) = (1 : Matrix (Fin r) (Fin r) ℂ) a b := by
  have := a.isLt; have := b.isLt
  rw [Matrix.one_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    exact hpk_one _ _ (by simp only [eI, esI]; omega)
  · have h' : a.val ≠ b.val := fun q => h (Fin.ext q)
    rw [if_neg h]
    exact hpk_zero _ _ (by simp only [eI, esI]; omega) (by simp only [eI, esI]; omega) (by simp only [eI, esI]; omega)
