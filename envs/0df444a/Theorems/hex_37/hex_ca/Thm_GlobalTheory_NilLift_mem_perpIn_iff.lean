-- Prove2me | Theorems.hex_37.hex_ca.Thm_GlobalTheory_NilLift_mem_perpIn_iff
-- name    : GlobalTheory.NilLift.mem_perpIn_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:59:13.094041+00:00
-- url     : https://prove2.me/theorems/37caf646-8167-53dc-8aa0-3ad40486a5d2
-- title:
--   Nil Lift: mem perp In iff
-- statement:
--   The Nil Lift construction uses the mem perp In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalIntegralLiftOfOrthogon.lean#L126-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalIntegralLiftOfOrthogon.lean#L126-L137

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalIntegralLiftOfOrthogon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLift

theorem GlobalTheory.NilLift.mem_perpIn_iff (I : AutInst) (x : I.GA) (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) (y : Fin I.n → I.E) :
    y ∈ perpIn I x S ↔ y ∈ lamX I x ∧ ∀ s ∈ S, Formalism.UG.hform (starRingEnd I.E) I.J s y = 0 := by sorry
