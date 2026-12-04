-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.integral_comp_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:07:28.713056+00:00
-- url     : https://prove2.me/submissions/667d3034-0ce5-45cc-8fd7-c30c900de22a

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Theorems.hex_08.hex_75.Thm_GroundTheory_Automorphic_Adele2_measurableEmbedding_vecMul
import Theorems.hex_98.hex_d2.Thm_GroundTheory_Automorphic_Adele2_map_vecMul_adeleMeasure2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution (g : GL (Fin 2) 𝔸[K]) (f : (Fin 2 → 𝔸[K]) → ℂ) :
    ∫ x, f (x ᵥ* (g : Matrix (Fin 2) (Fin 2) 𝔸[K])) ∂adeleMeasure2 K =
      (((IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det g) : ℝ))⁻¹ : ℂ) *
        ∫ x, f x ∂adeleMeasure2 K := by
  rw [← (measurableEmbedding_vecMul g).integral_map, map_vecMul_adeleMeasure2,
    integral_smul_measure, ENNReal.toReal_ofReal
      (inv_nonneg.2 (IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det g)).2.le),
    Complex.real_smul, Complex.ofReal_inv]
end GroundTheory.Automorphic.Adele2
