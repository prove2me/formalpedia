-- Prove2me | solution 1 for GlobalTheory.GLHaar.dL_ne_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:58:45.083107+00:00
-- url     : https://prove2.me/submissions/f08532cb-77a5-4723-9917-563720fe31bf

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_f5.hex_6c.Thm_GlobalTheory_GLHaar_range_jG
import Theorems.hex_54.hex_4d.Thm_GlobalTheory_GLHaar_dL_jG_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.GLHaar
theorem _root_.solution {x : Lie E a} (hx : x ∈ invSet E a) : dL x ≠ 0 := by
  rw [← range_jG] at hx
  obtain ⟨g, rfl⟩ := hx
  exact dL_jG_ne g
end GlobalTheory.GLHaar
