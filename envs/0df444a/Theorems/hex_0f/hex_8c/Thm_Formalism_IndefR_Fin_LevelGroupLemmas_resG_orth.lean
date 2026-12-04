-- Prove2me | Theorems.hex_0f.hex_8c.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_orth
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.resG_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:47:34.849178+00:00
-- url     : https://prove2.me/theorems/0f8c5d00-030e-5927-801f-b3a674f6f9ae
-- title:
--   Level Group Lemmas: res G orth
-- statement:
--   The Level Group Lemmas construction uses the res G orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L312-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L312-L317

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) {ε ε' : AF D.host.F}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.resG_orth (hε : IsIdempotentElem ε) (hε' : IsIdempotentElem ε') (h : ε * ε' = 0) (g : GA D V) :
    resG V ε g * resG V ε' g = resG V (ε + ε') g := by sorry
