-- Prove2me | Theorems.hex_2d.hex_95.Thm_GlobalTheory_PZ_LTExists_kur_eq
-- name    : GlobalTheory.PZ.LTExists.kur_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:42.547295+00:00
-- url     : https://prove2.me/theorems/2d951640-c629-58da-996e-6025541b9d5f
-- title:
--   LTExists: kur eq
-- statement:
--   The LTExists construction uses the kur eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L192-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L192-L204

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] omRel
attribute [local instance] omTop omExt
variable {l}

theorem GlobalTheory.PZ.LTExists.kur_eq : MaximalUnramifiedExtension l = maximalUnramifiedExtension ℚ_[l] (Om l) := by sorry
