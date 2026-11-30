-- Prove2me | Theorems.hex_27.hex_12.Thm_GlobalTheory_PZ_LTExists_resCard_eq
-- name    : GlobalTheory.PZ.LTExists.resCard_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:44.82213+00:00
-- url     : https://prove2.me/theorems/27124893-0613-53b2-bfe2-7bc9e55fd704
-- title:
--   LTExists: res Card eq
-- statement:
--   The LTExists construction uses the res Card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L206-L209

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

theorem GlobalTheory.PZ.LTExists.resCard_eq (K : FinExt l) : haveI := K.2; resCard K = Nat.card 𝓀[↥K.1] := by sorry
