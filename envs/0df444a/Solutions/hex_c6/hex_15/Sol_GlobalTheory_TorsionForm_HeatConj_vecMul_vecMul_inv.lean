-- Prove2me | solution 1 for GlobalTheory.TorsionForm.HeatConj.vecMul_vecMul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:05:46.270248+00:00
-- url     : https://prove2.me/submissions/64ad64e4-ca02-4441-b591-48fca8dc4243

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEqStatement
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Definitions.hex_d4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.HeatConj
namespace GlobalTheory.TorsionForm.HeatConj
theorem _root_.solution {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) (y : Fin g → ℂ) :
    y ᵥ* D ᵥ* D⁻¹ = y := by
  rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det D).1 hD), vecMul_one]
end GlobalTheory.TorsionForm.HeatConj
