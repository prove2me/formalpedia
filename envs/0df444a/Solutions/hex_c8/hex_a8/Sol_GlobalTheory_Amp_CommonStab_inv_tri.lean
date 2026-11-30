-- Prove2me | solution 1 for GlobalTheory.Amp.CommonStab.inv_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:59:42.639099+00:00
-- url     : https://prove2.me/submissions/40809175-f856-4ded-8943-05de8eed146b

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.CommonStab
variable {k r j : ℕ}
namespace GlobalTheory.Amp.CommonStab
theorem _root_.solution {α : Type} [LinearOrder α] {u : Matrix (Fin r) (Fin r) ℂ} (hu : IsUnit u.det) {β : Fin r → α}
    (h : u.BlockTriangular β) : u⁻¹.BlockTriangular β := by
  let _ := Matrix.invertibleOfIsUnitDet u hu
  exact Matrix.blockTriangular_inv_of_blockTriangular h
end GlobalTheory.Amp.CommonStab
