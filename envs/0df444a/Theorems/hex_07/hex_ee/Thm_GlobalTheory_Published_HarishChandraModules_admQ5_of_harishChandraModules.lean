-- Prove2me | Theorems.hex_07.hex_ee.Thm_GlobalTheory_Published_HarishChandraModules_admQ5_of_harishChandraModules
-- name    : GlobalTheory.Published.HarishChandraModules.admQ5_of_harishChandraModules
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:07:18.764738+00:00
-- url     : https://prove2.me/theorems/07eea910-6be3-5610-8390-38fe94ca255f
-- title:
--   Harish Chandra Modules: adm Q5 of harish Chandra Modules
-- statement:
--   The Harish Chandra Modules construction uses the adm Q5 of harish Chandra Modules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HarishChandraModulesOn.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HarishChandraModulesOn.lean#L48-L49

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions.TH (GrpData URep GKMod KFin Smooth ProvA)
open Formalism.MainNotions.SchurIrreducible (IrrU IsHCMod AdmGK IrrGK admQ5)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin UJset)
open GlobalTheory.Published.HarishChandraModules

theorem GlobalTheory.Published.HarishChandraModules.admQ5_of_harishChandraModules (h : HarishChandraModules) (X : ProvA) : admQ5 X := by sorry
