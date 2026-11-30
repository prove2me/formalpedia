-- Prove2me | Theorems.hex_28.hex_d4.Thm_GlobalTheory_AutFunCounterexample_topGroup_GA
-- name    : GlobalTheory.AutFunCounterexample.topGroup_GA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:03:38.43545+00:00
-- url     : https://prove2.me/theorems/28d4e615-6a29-5483-a534-52508af5d61a
-- title:
--   Aut Fun Counterexample: top Group GA
-- statement:
--   The Aut Fun Counterexample construction uses the top Group GA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L18-L21

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG

theorem GlobalTheory.AutFunCounterexample.topGroup_GA (D : D7) (V : HSp D) : IsTopologicalGroup (GA D V) := by sorry
