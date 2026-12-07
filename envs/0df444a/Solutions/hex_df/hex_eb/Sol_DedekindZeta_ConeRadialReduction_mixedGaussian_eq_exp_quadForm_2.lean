-- Prove2me | solution 2 for DedekindZeta.ConeRadialReduction.mixedGaussian_eq_exp_quadForm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:12.884384+00:00
-- url     : https://prove2.me/submissions/5c3503f1-b886-47e5-8de1-f32d5a7f9a0a

import Mathlib
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
import Definitions.hex_1f.hex_46.Def_DedekindZeta_MellinPrinciple
import Definitions.hex_7d.hex_01.Def_DedekindZeta_GammaIntegral
import Definitions.hex_9b.hex_ac.Def_DedekindZeta_ConeRadialReduction
set_option autoImplicit true
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory Module
open scoped Real ENNReal nonZeroDivisors
open DedekindZeta DedekindZeta.ConeRadialReduction
variable (K : Type*) [Field K] [NumberField K]
variable {K}
theorem solution (y : mixedSpace K) :
    Theta.mixedGaussian K y = Real.exp (-Real.pi * mixedQuadForm K y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
