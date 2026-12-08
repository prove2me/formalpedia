-- Prove2me | solution 3 for DedekindZeta.ConeRadialReduction.mem_normEqOneSurface
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:51:17.925595+00:00
-- url     : https://prove2.me/submissions/cbe6e949-fde6-4453-a686-e4aabee56058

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold normEqOneSurface; try unfold mixedEmbedding.fundamentalCone; try unfold mixedEmbedding.norm; first | rfl | ring | abel | norm_num | simp_all | grind)
