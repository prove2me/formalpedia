-- Prove2me | Theorems.hex_3f.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_Br_isExt_inv
-- name    : Formalism.L2.GlobalTheoryTheory.Br.isExt_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:20:44.390307+00:00
-- url     : https://prove2.me/theorems/3f02d2a4-c68c-59b1-81cf-893876e1792d
-- title:
--   Br: is Ext inv
-- statement:
--   The Br construction uses the is Ext inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/TilEqLevel.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/TilEqLevel.lean#L25-L33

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

theorem Formalism.L2.GlobalTheoryTheory.Br.isExt_inv {a a' : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) R} {A A' : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) R}
    (ha : IsExt D z0 φ a A) (hA : A' * A = 1) (ha' : a * a' = 1) : IsExt D z0 φ a' A' := by sorry
