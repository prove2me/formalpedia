-- Prove2me | Theorems.hex_3b.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhit_of_all
-- name    : PositivityTheory.SiegelWeilFormula.Gunr.unrWhit_of_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:58:44.477857+00:00
-- url     : https://prove2.me/theorems/3bc51090-5328-5727-897b-a0bac58276c7
-- title:
--   Gunr: unr Whit of all
-- statement:
--   The Gunr construction uses the unr Whit of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L38-L39

import Definitions.hex_8d.hex_63.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_TraceDual
import Definitions.hex_62.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
variable {F : Type} [Field F] [NumberField F]
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct

theorem PositivityTheory.SiegelWeilFormula.Gunr.unrWhit_of_all (h : UnrWhitAll) : UnrWhit := by sorry
