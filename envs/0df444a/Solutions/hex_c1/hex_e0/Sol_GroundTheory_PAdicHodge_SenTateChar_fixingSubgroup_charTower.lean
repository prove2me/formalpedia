-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.fixingSubgroup_charTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:51:36.904549+00:00
-- url     : https://prove2.me/submissions/5794edd3-c9bb-4fdf-b2b9-eb6320a832a3

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_b4.hex_17.Thm_GroundTheory_PAdicHodge_SenTateChar_isClosed_charTowerGal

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
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (k : ℕ) :
    (charTower η k).fixingSubgroup = charTowerGal η k :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨charTowerGal η k, isClosed_charTowerGal hη k⟩
end GroundTheory.PAdicHodge.SenTateChar
