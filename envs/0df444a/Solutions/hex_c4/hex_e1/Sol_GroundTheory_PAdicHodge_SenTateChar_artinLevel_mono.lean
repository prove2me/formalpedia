-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.artinLevel_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:52:15.706301+00:00
-- url     : https://prove2.me/submissions/e92ceabc-3f81-43b4-baf2-8746f2cb3cb1

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_f2.hex_cd.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_spec
import Theorems.hex_e4.hex_10.Thm_GroundTheory_PAdicHodge_SenTateChar_artinImage_antitone
import Theorems.hex_79.hex_14.Thm_GroundTheory_PAdicHodge_SenTateChar_unitsOneAdd_antitone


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
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hA : ∀ n, artinImage K η n ≠ ⊥) : Monotone (artinLevel K η) := by
  intro n n' hnn'
  obtain ⟨-, a, ha, ha'⟩ := artinLevel_spec (hA n')
  have h1 := (artinLevel_spec (hA n)).1 (artinImage_antitone η hnn' ha)
  by_contra hlt
  push Not at hlt
  exact ha' (unitsOneAdd_antitone (by omega) h1)
end GroundTheory.PAdicHodge.SenTateChar
