-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.inv_mul_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:43:10.888268+00:00
-- url     : https://prove2.me/submissions/1d3aaae7-9bde-4077-87ea-0abbada25d1d

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_dc.hex_ec.Thm_GlobalTheory_Amp_NfMid_unit_det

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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfMid
variable {k r : ℕ}
namespace GlobalTheory.Amp.NfMid
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) (v : Fin (2 * r + k + 1) → ℂ) : g⁻¹ *ᵥ (g *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (unit_det hg), one_mulVec]
end GlobalTheory.Amp.NfMid
