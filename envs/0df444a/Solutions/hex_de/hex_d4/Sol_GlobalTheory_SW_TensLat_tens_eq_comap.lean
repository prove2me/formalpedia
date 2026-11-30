-- Prove2me | solution 1 for GlobalTheory.SW.TensLat.tens_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:15.591092+00:00
-- url     : https://prove2.me/submissions/a555cbc3-ef87-4d70-9375-5cbebcdf3100

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_21.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_TraceFormBilinSeparatingLeftIff
import Definitions.hex_04.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocalizedModuleSubtype
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensLat
noncomputable section
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
namespace GlobalTheory.SW.TensLat
theorem _root_.solution (A : Lt E n) (B : Lt E r) :
    tens A B = (tens B A).comap (Matrix.transposeAddEquiv (Fin n) (Fin r) E).toAddMonoidHom := by
  have key : ∀ {n r : ℕ} (A : Lt E n) (B : Lt E r), tens A B ≤
      (tens B A).comap (Matrix.transposeAddEquiv (Fin n) (Fin r) E).toAddMonoidHom :=
    fun A B => tens_le fun v hv u hu => by
      change (vecMulVec v u)ᵀ ∈ tens B A
      rw [Matrix.transpose_vecMulVec]
      exact pure_mem hu hv
  exact le_antisymm (key A B) fun y hy => key B A hy
end GlobalTheory.SW.TensLat
