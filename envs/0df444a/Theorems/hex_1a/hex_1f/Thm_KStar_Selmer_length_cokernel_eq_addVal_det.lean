-- Prove2me | Theorems.hex_1a.hex_1f.Thm_KStar_Selmer_length_cokernel_eq_addVal_det
-- name    : KStar.Selmer.length_cokernel_eq_addVal_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:04:02.470091+00:00
-- url     : https://prove2.me/theorems/1a1f5013-56e8-49ce-a08d-6cfd85e23b65
-- title:
--   Selmer: length cokernel eq add Val det
-- statement:
--   The Selmer construction uses the length cokernel eq add Val det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthDet.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthDet.lean#L52-L68

import Definitions.hex_bb.hex_21.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_HasSmithOfOne
import Definitions.hex_10.hex_c3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {n : Type*} [Fintype n] [DecidableEq n]

theorem KStar.Selmer.length_cokernel_eq_addVal_det (Φ : Matrix n n O) :
    Module.length O (H2 Φ) = IsDiscreteValuationRing.addVal O Φ.det := by sorry
