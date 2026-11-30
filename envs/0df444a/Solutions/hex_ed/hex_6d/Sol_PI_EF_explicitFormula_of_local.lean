-- Prove2me | solution 1 for PI.EF.explicitFormula_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:11.232023+00:00
-- url     : https://prove2.me/submissions/7b36bbea-feea-451d-a34f-f459b57d912a

import Mathlib
import Definitions.hex_ec.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_ExplicitFormulaFromGluing
import Definitions.hex_01.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_GoodHeight
import Definitions.hex_74.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronKernelB
import Definitions.hex_32.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronSumBound
import Definitions.hex_8b.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronTruncOf
import Definitions.hex_5f.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronLOf
import Definitions.hex_3d.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectProofs
import Definitions.hex_ed.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LStructC
import Definitions.hex_f2.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_Contour
import Definitions.hex_1a.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LogDerivBounds
import Definitions.hex_63.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RegZero
import Definitions.hex_19.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_ShiftBoundOf
import Definitions.hex_0f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_Assemble
import Theorems.hex_8a.hex_d4.Thm_PI_EF_PK_perronL_of
import Theorems.hex_f9.hex_ce.Thm_PI_EF_PK_perronTrunc_of
import Theorems.hex_15.hex_26.Thm_PI_EF_PK_perron_kernel_single_term
import Theorems.hex_78.hex_8a.Thm_PI_EF_explicitFormula_of_perron_shift
import Theorems.hex_f0.hex_08.Thm_PI_EF_glueContour
import Theorems.hex_3b.hex_f7.Thm_PI_EF_goodHeightExists_of
import Theorems.hex_ff.hex_23.Thm_PI_EF_logDerivHoriz_of
import Theorems.hex_30.hex_17.Thm_PI_EF_logDerivLeft_of
import Theorems.hex_03.hex_30.Thm_PI_EF_perronSumBound
import Theorems.hex_86.hex_9a.Thm_PI_EF_rectResidue
import Theorems.hex_ae.hex_7c.Thm_PI_EF_regAtZero_of
import Theorems.hex_b9.hex_fa.Thm_PI_EF_regularPart
import Theorems.hex_f1.hex_18.Thm_PI_EF_shiftBound_of
import Theorems.hex_bc.hex_5a.Thm_PI_EF_truncChange_of
import Theorems.hex_f4.hex_0b.Thm_PI_EF_zeroLocus
import Theorems.hex_53.hex_d7.Thm_PI_EF_zerosFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF
namespace PI.EF
theorem _root_.solution (hZW : PI.ZerosWindow) (hLL : ∃ C, 0 < C ∧ LocalLemma C)
    (hSides : GlueSides) : PI.ExplicitFormula := by
  obtain ⟨Cw, hCw, hW⟩ := hZW
  obtain ⟨Cl, hCl, hL⟩ := hLL
  have hκ0 : (0 : ℝ) < 12 * Cw + 4 := by linarith
  have hCI : ContourIdentity := glueContour rectResidue zeroLocus zerosFinite
  have hH : ∃ C, 0 < C ∧ LogDerivHoriz (12 * Cw + 4) C :=
    ⟨_, by have := mul_pos hCw hκ0; linarith, logDerivHoriz_of hCw.le hCl.le hκ0 hW hL zeroLocus⟩
  have hLf : ∃ C, 0 < C ∧ LogDerivLeft C := ⟨_, by linarith, logDerivLeft_of hCw.le hCl.le hW hL zeroLocus⟩
  obtain ⟨Cs, hCs, hS⟩ := hSides (12 * Cw + 4) hκ0 hH hLf
  exact explicitFormula_of_perron_shift (12 * Cw + 4)
    ⟨500, by norm_num, PK.perronL_of (by norm_num) (PK.perronTrunc_of PK.perron_kernel_single_term perronSumBound)⟩
    ⟨Cs + (Cw + Cl) + 3, by linarith,
      shiftBound_of hκ0 hCs.le (by linarith) regularPart hCI hS (regAtZero_of hW hL)⟩
    (goodHeightExists_of hCw.le hW)
    ⟨4 * Cw, by linarith, truncChange_of hCw.le hW⟩ zerosFinite
end PI.EF
