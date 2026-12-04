-- Prove2me | Theorems.hex_10.hex_ca.Thm_GroundTheory_PAdicHodge_SenTateChar_artinGal_antitone
-- name    : GroundTheory.PAdicHodge.SenTateChar.artinGal_antitone
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:21:59.977557+00:00
-- url     : https://prove2.me/theorems/10ca1b3e-93bf-5494-b5e2-cd58482fb3f9
-- title:
--   Sen Tate Char: artin Gal antitone
-- statement:
--   The Sen Tate Char construction uses the artin Gal antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L105-L106

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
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

theorem GroundTheory.PAdicHodge.SenTateChar.artinGal_antitone : Antitone (artinGal K) := by sorry
