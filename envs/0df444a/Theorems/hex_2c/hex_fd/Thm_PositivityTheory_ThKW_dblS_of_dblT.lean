-- Prove2me | Theorems.hex_2c.hex_fd.Thm_PositivityTheory_ThKW_dblS_of_dblT
-- name    : PositivityTheory.ThKW.dblS_of_dblT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:59:06.465504+00:00
-- url     : https://prove2.me/theorems/2cfdcaa9-3e6a-51fa-a3eb-3e02ce4d8411
-- title:
--   Th KW: dbl S of dbl T
-- statement:
--   The Th KW construction uses the dbl S of dbl T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/TargetDoubling.lean#L93-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/TargetDoubling.lean#L93-L127

import Mathlib
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Definitions.hex_8f.hex_35.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_TargetDoubling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.IndefR.DatumF Sw
set_option maxHeartbeats 400000

theorem PositivityTheory.ThKW.dblS_of_dblT (H : TargetDoubling) : SourceDoubling := by sorry
