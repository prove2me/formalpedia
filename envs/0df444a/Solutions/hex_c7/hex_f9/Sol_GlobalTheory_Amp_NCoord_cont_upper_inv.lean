-- Prove2me | solution 1 for GlobalTheory.Amp.NCoord.cont_upper_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:18:56.766305+00:00
-- url     : https://prove2.me/submissions/1a7a58c8-5a2a-49e1-8a32-aa015668b6d1

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Theorems.hex_2d.hex_69.Thm_GlobalTheory_Amp_NCoord_cont_upper
import Theorems.hex_be.hex_ca.Thm_GlobalTheory_Amp_NCoord_det_upper
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NCoord
variable {k r : ℕ}
namespace GlobalTheory.Amp.NCoord
theorem _root_.solution (r : ℕ) : Continuous fun x : UT r → ℂ => (upper x)⁻¹ := by
  have h : (fun x : UT r → ℂ => (upper x)⁻¹) = fun x => (upper x).adjugate := by
    funext x
    rw [Matrix.inv_def, det_upper, Ring.inverse_one, one_smul]
  rw [h]
  exact (cont_upper r).matrix_adjugate
end GlobalTheory.Amp.NCoord
