-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.artinImage_le_of_conductor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:49:08.022488+00:00
-- url     : https://prove2.me/submissions/6f224381-2a66-4990-b04b-fac164433ea8

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_dd.hex_9d.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_charTower_eq_one_iff
import Theorems.hex_32.hex_25.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_mem_upperRamificationGroup_iff
import Theorems.hex_26.hex_1d.Thm_GroundTheory_LocalField_upperRamificationGroup_natCast_eq_bot_iff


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
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) [FiniteDimensional K (charTower η 2)]
    [IsAbelianGalois K (charTower η 2)] {n : ℕ} (hn : conductor (charTower η 2) ≤ n) :
    artinImage K η n ≤ unitsOneAdd p 2 := by
  rintro _ ⟨ρ, hρ, rfl⟩
  have h1 := (restrictNormalHom_mem_upperRamificationGroup_iff hη 2 n ρ).2
    (Subgroup.mem_sup_left ⟨ρ, hρ, rfl⟩)
  rw [(upperRamificationGroup_natCast_eq_bot_iff (charTower η 2) n).2 hn, Subgroup.mem_bot] at h1
  exact (restrictNormalHom_charTower_eq_one_iff hη 2 ρ).1 h1
end GroundTheory.PAdicHodge.SenTateChar
