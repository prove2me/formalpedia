-- Prove2me | Theorems.hex_2f.hex_0c.Thm_KStar_Selmer_specLength_eq_addVal
-- name    : KStar.Selmer.specLength_eq_addVal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:48:17.984212+00:00
-- url     : https://prove2.me/theorems/2f0c2585-a3a6-43c0-985c-493a6cd435a7
-- title:
--   Selmer: spec Length eq add Val
-- statement:
--   The Selmer construction uses the spec Length eq add Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthDet.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthDet.lean#L70-L73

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

theorem KStar.Selmer.specLength_eq_addVal {Λ : Type*} [CommRing Λ] (ψ : Λ →+* O) (Φ : Matrix n n Λ) :
    specLength ψ Φ = IsDiscreteValuationRing.addVal O (ψ Φ.det) := by sorry
