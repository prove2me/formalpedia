-- Prove2me | solution 1 for GroundTheory.PAdicHodge.filTensor_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:37:33.785841+00:00
-- url     : https://prove2.me/submissions/2b3be8ce-4289-4438-94a6-6f90dc24fc4a

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_c7.hex_4a.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_fil_antitone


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
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (V : Type*) [AddCommGroup V]
  [Module ℚ_[p] V]
variable {K V}
variable (K V)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Antitone (filTensor K V) := fun _ _ hij =>
  Submodule.span_mono fun _ ⟨b, hb, w, hx⟩ =>
    ⟨b, IsPerfectoidField.fil_antitone ℂ_[p] p hij hb, w, hx⟩
end GroundTheory.PAdicHodge
