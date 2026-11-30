-- Prove2me | Theorems.hex_12.hex_ee.Thm_GlobalTheory_CompanionTheory_SW_Core_StdChar_stdChar_apply
-- name    : GlobalTheory.CompanionTheory.SW.Core.StdChar.stdChar_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:40.011074+00:00
-- url     : https://prove2.me/theorems/12ee0ebb-2b38-53c9-91dc-3e8b6c4bfcc0
-- title:
--   Std Char: std Char apply
-- statement:
--   The Std Char construction uses the std Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/StandardAdelicCharacter.lean#L107-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/StandardAdelicCharacter.lean#L107-L107

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_da.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.StdChar
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.Core.StdChar.stdChar_apply (x : A F) : stdChar F x = charFun F x := by sorry
