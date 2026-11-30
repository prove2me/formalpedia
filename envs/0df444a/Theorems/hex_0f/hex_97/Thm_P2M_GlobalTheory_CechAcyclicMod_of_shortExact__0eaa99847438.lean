-- Prove2me | Theorems.hex_0f.hex_97.Thm_P2M_GlobalTheory_CechAcyclicMod_of_shortExact__0eaa99847438
-- name    : P2M_GlobalTheory_CechAcyclicMod_of_shortExact__0eaa99847438
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:50.604639+00:00
-- url     : https://prove2.me/theorems/0f97b6d2-b6c9-5f9d-937a-2ce36173bf1e
-- title:
--   P2 M Global Theory Cech Acyclic Mod of short Exact  0eaa99847438: P2 M Global Theory Cech Acyclic Mod of short Exact  0eaa99847438
-- statement:
--   The P2 M Global Theory Cech Acyclic Mod of short Exact  0eaa99847438 construction uses the P2 M Global Theory Cech Acyclic Mod of short Exact  0eaa99847438 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfAcyclic.lean#L312-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfAcyclic.lean#L312-L314

import Mathlib
import Definitions.hex_0e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PresheafCubeExactAtSuccOfSurjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CohomologyPresheafFunctorMapAppApply
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_08.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsAddEquivOfSurjectiveOfKerIff
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type}
variable {V : X.Opens} {U : ι → X.Opens} {F G : X.Modules}

theorem P2M_GlobalTheory_CechAcyclicMod_of_shortExact__0eaa99847438 {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : CechAcyclicMod V U S.X₁) (h₃ : CechAcyclicMod V U S.X₃) : CechAcyclicMod V U S.X₂ := by sorry

alias «GlobalTheory».«CechAcyclicMod».«of_shortExact₂» := P2M_GlobalTheory_CechAcyclicMod_of_shortExact__0eaa99847438
