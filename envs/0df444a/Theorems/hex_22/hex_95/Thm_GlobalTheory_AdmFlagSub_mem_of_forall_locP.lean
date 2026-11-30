-- Prove2me | Theorems.hex_22.hex_95.Thm_GlobalTheory_AdmFlagSub_mem_of_forall_locP
-- name    : GlobalTheory.AdmFlagSub.mem_of_forall_locP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:03.426026+00:00
-- url     : https://prove2.me/theorems/22955223-79ec-50e7-ad66-8685f2db28b7
-- title:
--   Adm Flag Sub: mem of forall loc P
-- statement:
--   The Adm Flag Sub construction uses the mem of forall loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlag.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlag.lean#L36-L49

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_69.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdmFlagSub
open IsDedekindDomain Formalism.HermitianLatticesTheory

theorem GlobalTheory.AdmFlagSub.mem_of_forall_locP {E W : Type} [Field E] [NumberField E] [AddCommGroup W]
    [Module (𝓞 E) W] (N : Submodule (𝓞 E) W) (x : W)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), x ∈ (haveI := P.isPrime; localization₂ P.asIdeal N)) : x ∈ N := by sorry
