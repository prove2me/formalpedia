-- Prove2me | Theorems.hex_28.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_Br_isExt_mul
-- name    : Formalism.L2.GlobalTheoryTheory.Br.isExt_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:17.662486+00:00
-- url     : https://prove2.me/theorems/289a0134-a8ac-57c6-b41b-568474d245a2
-- title:
--   Br: is Ext mul
-- statement:
--   The Br construction uses the is Ext mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/TilEqLevel.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/TilEqLevel.lean#L17-L23

import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7}
variable {z0 : Fin (D.R.N D.R.m) → D.host.E} {R : Type} [CommRing R] {φ : D.host.E →+* R}

theorem Formalism.L2.GlobalTheoryTheory.Br.isExt_mul {a b : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) R} {A B : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) R}
    (ha : IsExt D z0 φ a A) (hb : IsExt D z0 φ b B) : IsExt D z0 φ (a * b) (A * B) := by sorry
