-- Prove2me | Theorems.hex_0e.hex_48.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_frGL_val__fd3268962e6d
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_frGL_val__fd3268962e6d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:47:51.729304+00:00
-- url     : https://prove2.me/theorems/0e483b28-0f61-570f-aced-b3c26c0784cb
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas fr GL val  fd3268962e6d: P2 M Formalism Indef R Fin Level Group Lemmas fr GL val  fd3268962e6d
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas fr GL val  fd3268962e6d construction uses the P2 M Formalism Indef R Fin Level Group Lemmas fr GL val  fd3268962e6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L378-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L378-L383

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
variable {D : D7} (V : HSp D) {ε : AF D.host.F}

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_frGL_val__fd3268962e6d {n : ℕ} (β : GL (Fin n) (Lev.EAf D)) (y : GL (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E)) :
    ((Formalism.L2.DIV.frGL β y : GL (Fin n) (Lev.EAf D)) : Matrix (Fin n) (Fin n) (Lev.EAf D)) =
      (β : Matrix (Fin n) (Fin n) (Lev.EAf D)) *
        (y : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E)).map
          (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype *
        ((β⁻¹ : GL (Fin n) (Lev.EAf D)) : Matrix (Fin n) (Fin n) (Lev.EAf D)) := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«frGL_val'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_frGL_val__fd3268962e6d
