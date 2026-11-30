-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.unit_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:27:43.077517+00:00
-- url     : https://prove2.me/submissions/a851bfa9-7f7a-4ed0-8ef6-9f0a97a9c88f

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_42.hex_83.Thm_GlobalTheory_Amp_NfMid_det_H
import Theorems.hex_8d.hex_22.Thm_Formalism_QuantumDeterminants_unitary_group_holds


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
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) : IsUnit g.det := ((unitary_group_holds _ _ det_H).2.2 g hg).1
end GlobalTheory.Amp.NfMid
