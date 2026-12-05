-- Prove2me | solution 1 for GlobalTheory.LevelFormsReal.integral_im_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:14:01.649587+00:00
-- url     : https://prove2.me/submissions/3f36fe0b-0616-4d9e-9d06-9453935ae503

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_ed.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeffStatement
import Definitions.hex_30.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityBigCellEqProdLevelWeightsMulTopFormStatement
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormDiagonalBigCellImEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.LevelFormsReal
theorem solution {f : ℂ → ℂ} (hf : ∀ t, t ≠ 0 → (f t).im = 0) :
    (∫ t : ℂ, f t).im = 0 := by
  by_cases hi : Integrable f
  · have h1 : (∫ t : ℂ, f t).im = ∫ t : ℂ, (f t).im := (integral_im hi).symm
    rw [h1]
    apply integral_eq_zero_of_ae
    have : ∀ᵐ t : ℂ, t ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [this] with t ht
    exact hf t ht
  · rw [integral_undef hi]; simp
