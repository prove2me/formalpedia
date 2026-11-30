-- Prove2me | Theorems.hex_15.hex_f3.Thm_Formalism_L2_Herm_HermTied_cls_nonempty
-- name    : Formalism.L2.Herm.HermTied.cls_nonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:39:18.763443+00:00
-- url     : https://prove2.me/theorems/15f36afa-484d-56a3-8cc2-beedb4ad98ec
-- title:
--   Herm Tied: cls nonempty
-- statement:
--   The Herm Tied construction uses the cls nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/ClsNonempty.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/ClsNonempty.lean#L33-L38

import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Definitions.hex_66.hex_a8.Def_Formalism_LocalToGlobal_HermitianColumns_CocycleZeroMemInvariants
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Herm.HermTied.cls_nonempty {D : D7} (H : HermTied D) (u : D.what₂.Word) (i : ℕ) (hm : i ≤ D.R.m) :
    Nonempty ((D.mem u).C.cls i) := by sorry
