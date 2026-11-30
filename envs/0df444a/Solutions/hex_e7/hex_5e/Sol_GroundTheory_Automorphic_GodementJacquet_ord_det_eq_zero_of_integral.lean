-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.ord_det_eq_zero_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:49.242929+00:00
-- url     : https://prove2.me/submissions/f74ebfbd-f07c-460b-9566-b553c9ee3b5b

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_eb.hex_a8.Thm_GroundTheory_Automorphic_GodementJacquet_det_mem_integer_of_fintype
import Theorems.hex_95.hex_0a.Thm_GroundTheory_Automorphic_GodementJacquet_ord_eq_zero_of_mul_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι F)
    (h₁ : ∀ i j, (g : Matrix ι ι F) i j ∈ 𝒪[F])
    (h₂ : ∀ i j, ((g⁻¹ : GL ι F) : Matrix ι ι F) i j ∈ 𝒪[F]) :
    LocalField.ord (g : Matrix ι ι F).det = 0 :=
  ord_eq_zero_of_mul_eq_one
    (by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one])
    (det_mem_integer_of_fintype h₁) (det_mem_integer_of_fintype h₂)
end GroundTheory.Automorphic.GodementJacquet
