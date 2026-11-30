-- Prove2me | Theorems.hex_33.hex_1c.Thm_GlobalTheory_exists_veryAmpleBy_of_lbIso
-- name    : GlobalTheory.exists_veryAmpleBy_of_lbIso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:43:00.285934+00:00
-- url     : https://prove2.me/theorems/331c3e85-272b-5c07-937f-b35b6d3a840b
-- title:
--   Global Theory: exists very Ample By of lb Iso
-- statement:
--   The Global Theory construction uses the exists very Ample By of lb Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverIffIsProperAndExistsIsAmpleLB.lean#L365-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverIffIsProperAndExistsIsAmpleLB.lean#L365-L371

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
variable {R : Type} [CommRing R] {L : LB X}

theorem GlobalTheory.exists_veryAmpleBy_of_lbIso {f : X ⟶ Sp R} {B : LB X} (hL : L.IsLB) (hB : B.IsLB) (H : LBIso L B) {M : ℕ}
    {s : Fin (M + 1) → L.Sec} (h : VeryAmpleBy f L s) : ∃ t : Fin (M + 1) → B.Sec, VeryAmpleBy f B t := by sorry
