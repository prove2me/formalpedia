-- Prove2me | Theorems.hex_10.hex_af.Thm_Gp91_GlobalTheory_isMod_smooth_of_isDS
-- name    : Gp91.GlobalTheory.isMod_smooth_of_isDS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:31:15.303768+00:00
-- url     : https://prove2.me/theorems/10aff29a-8e35-561c-8c11-f86aa63ff85d
-- title:
--   Global Theory: is Mod smooth of is DS
-- statement:
--   The Global Theory construction uses the is Mod smooth of is DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/CayleyEndomorphismsModular.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/CayleyEndomorphismsModular.lean#L23-L33

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_5c.hex_85.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_8c.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuantumDeterminantEigenvalueStatement
import Definitions.hex_9a.hex_3b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CayleyEndomorphismsUnitaryStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_2d.hex_e3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CayleyEndomorphismsModular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory

theorem Gp91.GlobalTheory.isMod_smooth_of_isDS : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (R : Rep k r), 1 ≤ k → R.IsDG ε mu → ∀ (Q : Mx k r) (E : (Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ R.smSub)), PI.UpqRep.IsCayleyU k r ε Q → R.IsE Q E → IsMod ε E mu := by sorry
