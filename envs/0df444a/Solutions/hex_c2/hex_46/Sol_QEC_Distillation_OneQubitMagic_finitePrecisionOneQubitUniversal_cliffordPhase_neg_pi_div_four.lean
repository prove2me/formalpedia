-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.finitePrecisionOneQubitUniversal_cliffordPhase_neg_pi_div_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T05:21:42.325761+00:00
-- url     : https://prove2.me/submissions/325fc8c6-249d-4882-9691-de93154c5241

import Definitions.hex_d0.hex_06.Def_QEC_Distillation_Universality_SU2GeneratedDensity
import Mathlib.NumberTheory.Niven
import Definitions.hex_18.hex_94.Def_QEC_Distillation_Universality_HAngleUniversality
import Theorems.hex_9c.hex_81.Thm_QEC_Distillation_OneQubitMagic_hAngleWord_mem_generated
import Theorems.hex_85.hex_7a.Thm_QEC_Distillation_OneQubitMagic_hAngleWord_eq_axisCircle
import Theorems.hex_83.hex_20.Thm_QEC_Distillation_OneQubitMagic_hAngleConjugateWord_mem_generated
import Theorems.hex_8c.hex_24.Thm_QEC_Distillation_OneQubitMagic_hAngleConjugateWord_eq_axisCircle
import Theorems.hex_0d.hex_fb.Thm_QEC_Distillation_OneQubitMagic_hAngleAxis_nonparallel
import Theorems.hex_9c.hex_da.Thm_QEC_Distillation_OneQubitMagic_hAngle_div_two_pi_irrational
import Theorems.hex_20.hex_f3.Thm_QEC_Distillation_finitePrecisionOneQubitUniversal_of_irrational_axis_words


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open GeneratedUniversality
namespace QEC.Distillation.OneQubitMagic
theorem _root_.solution :
    FinitePrecisionOneQubitUniversal
      (cliffordPhaseGenerators (-Real.pi / 4)) :=
  finitePrecisionOneQubitUniversal_of_irrational_axis_words
    (cliffordPhaseGenerators (-Real.pi / 4))
    hAngleAxis hAngleConjugateAxis hAngle hAngleWord hAngleConjugateWord
    hAngleWord_mem_generated hAngleWord_eq_axisCircle
    hAngleConjugateWord_mem_generated hAngleConjugateWord_eq_axisCircle
    hAngle_div_two_pi_irrational hAngleAxis_nonparallel
end QEC.Distillation.OneQubitMagic
