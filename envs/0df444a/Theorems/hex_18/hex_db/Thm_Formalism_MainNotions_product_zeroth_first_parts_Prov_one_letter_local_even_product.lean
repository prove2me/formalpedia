-- Prove2me | Theorems.hex_18.hex_db.Thm_Formalism_MainNotions_product_zeroth_first_parts_Prov_one_letter_local_even_product
-- name    : Formalism.MainNotions.product_zeroth_first_parts.Prov.one_letter_local_even_product
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:02.071909+00:00
-- url     : https://prove2.me/theorems/18dbc9b1-d906-53e5-91d9-7df44c63db67
-- title:
--   Prov: one letter local even product
-- statement:
--   The Prov construction uses the one letter local even product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L325-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L325-L328

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions

theorem Formalism.MainNotions.product_zeroth_first_parts.Prov.one_letter_local_even_product {D : Formalism.BasicNotions.D7} (X : Prov D) (i : D.jet.Sit1) : Even ((X.loc1 i).N0 * (X.loc1 i).N1) := by sorry
