-- Prove2me | Theorems.hex_14.hex_4f.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_resS_idemAt__b28a94918f3f
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_resS_idemAt__b28a94918f3f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:35:28.927401+00:00
-- url     : https://prove2.me/theorems/144f8e02-a7bd-5d01-9835-4881722e3695
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas res S idem At  b28a94918f3f: P2 M Formalism Indef R Fin Level Group Lemmas res S idem At  b28a94918f3f
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas res S idem At  b28a94918f3f construction uses the P2 M Formalism Indef R Fin Level Group Lemmas res S idem At  b28a94918f3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L544-L591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L544-L591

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
set_option maxHeartbeats 1000000

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_resS_idemAt__b28a94918f3f {e : AE D} {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : Formalism.L2.NTheta.IsIdemAt e PP)
    (e' : Formalism.L2.Herm.intAf D.host.F D.host.E) (he' : (e' : Lev.EAf D) = toEAf D e) :
    Formalism.L2.DIV.resS D.host.F PP e' = 1 := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«resS_idemAt'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_resS_idemAt__b28a94918f3f
