-- Prove2me | Theorems.hex_10.hex_7d.Thm_Formalism_L2_Col_hxm_crd_frame
-- name    : Formalism.L2.Col.hxm_crd_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:03:49.899078+00:00
-- url     : https://prove2.me/theorems/107da3e2-562e-59d5-8d5a-94d0abc995db
-- title:
--   Col: hxm crd frame
-- statement:
--   The Col construction uses the hxm crd frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvG.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvG.lean#L87-L93

import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}

theorem Formalism.L2.Col.hxm_crd_frame (i : ℕ) (hi : i ≤ D.R.m) (b : Fin (D.sp.X i).rank) :
    CF.crdN D i hi ((D.sp.X i).frame b) = Pi.single (finCongr (CF.rankN D i hi) b) (1 : D.host.E) := by sorry
