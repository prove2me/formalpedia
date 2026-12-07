-- Prove2me | solution 2 for DedekindZeta.ConeRadialReduction.mem_normEqOneSurface
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:12:28.2328+00:00
-- url     : https://prove2.me/submissions/ab12fba1-cea9-4e88-8cac-c6c3a7ca3cd0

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
theorem solution {x : mixedSpace K} :
    x ∈ normEqOneSurface K ↔
      x ∈ mixedEmbedding.fundamentalCone K ∧ mixedEmbedding.norm x = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
