-- Prove2me | Theorems.hex_3d.hex_46.Thm_GlobalTheory_Mem_Osc_isOsc_rankOne
-- name    : GlobalTheory.Mem.Osc.isOsc_rankOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:50:40.79294+00:00
-- url     : https://prove2.me/theorems/3d466683-f64b-5db6-b2e2-7201510bb95b
-- title:
--   Osc: is Osc rank One
-- statement:
--   The Osc construction uses the is Osc rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L549-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L549-L551

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Osc
attribute [instance] Fock.nacg Fock.ips Fock.cs
open MvPolynomial GlobalTheory.Oscillator
variable {P Q : ℕ} {T0 : GrpData P Q}

theorem GlobalTheory.Mem.Osc.isOsc_rankOne [Unique (Ix P Q)] (T0 : GrpData P Q) :
    IsOsc T0 (seqFock (Ix P Q)) (GlobalTheory.Osc.rankOneRep T0) := by sorry
