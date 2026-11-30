-- Prove2me | solution 1 for BookProof.ScalaronHermiteEsa.potCore_deficiencyTrivialAt
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:21:17.606014+00:00
-- url     : https://prove2.me/submissions/60c5ff0a-1749-4aee-9011-37854001fcdf

-- Generated from ChapterScalaronHermiteEsa.lean — solution of BookProof.ScalaronHermiteEsa.potCore_deficiencyTrivialAt
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Theorems.hex_1d.hex_53.Thm_BookProof_ScalaronHermiteEsa_ae_eq_zero_of_moments_of_gaussExpDecay
import Theorems.hex_42.hex_4a.Thm_BookProof_ScalaronHermiteEsa_gaussExpDecay_potential_sub
import Theorems.hex_7e.hex_df.Thm_BookProof_ScalaronHermiteEsa_moments_of_deficiency
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
open BookProof.ScalaronHermiteEsa




open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {W : Vd d → ℝ} (hWc : Continuous W) (hWb : ExpBounded W)
    {z : ℂ} (hz : z.im ≠ 0) :
    DeficiencyTrivialAt (polyGaussCore (d := d)) (potCore W hWc hWb) z := by

  intro w hw
  have hu := gaussExpDecay_potential_sub hWc hWb z w
  have hzero := ae_eq_zero_of_moments_of_gaussExpDecay hu
    (moments_of_deficiency hWc hWb hw)
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hzero] with x hx
  have hne : ((W x : ℝ) : ℂ) - z ≠ 0 := by
    intro h
    apply hz
    have : (((W x : ℝ) : ℂ) - z).im = 0 := by rw [h]; simp
    simpa using this
  exact (mul_eq_zero.mp hx).resolve_left hne
