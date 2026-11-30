-- Prove2me | Theorems.hex_41.hex_e7.Thm_GlobalTheory_Mass_Model_unitaryMass_map_eq
-- name    : GlobalTheory.Mass.Model.unitaryMass_map_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:50.339137+00:00
-- url     : https://prove2.me/theorems/41e746a0-1034-56ef-bbeb-a927ebf7fbf6
-- title:
--   Model: unitary Mass map eq
-- statement:
--   The Model construction uses the unitary Mass map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L262-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L262-L272

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mass.Model.unitaryMass_map_eq {D : D7} (V : HSp D)
    {π : GA D V →* HA (Af D.host.F) D.sp.cm.sig V.gram} (h : IsFinProj D.sp.cm.sig V.gram π)
    (K : Subgroup (GA D V)) :
    unitaryMass D.sp.cm.sig V.gram (K.map π) = classMass (GQ V) (K ⊔ GinfC V) := by sorry
