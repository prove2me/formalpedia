-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.artinImage_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:41:21.529465+00:00
-- url     : https://prove2.me/submissions/6644f77d-3961-4cf0-ba62-685b519e164f

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_10.hex_ca.Thm_GroundTheory_PAdicHodge_SenTateChar_artinGal_antitone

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
variable {η}
variable (η)
variable {η}
variable (K) [FiniteDimensional ℚ_[p] K]
variable {K}
variable (η)
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution : Antitone (artinImage K η) := fun _ _ h =>
  Subgroup.map_mono (artinGal_antitone h)
end GroundTheory.PAdicHodge.SenTateChar
