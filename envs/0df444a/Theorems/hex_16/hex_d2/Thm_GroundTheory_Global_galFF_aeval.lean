-- Prove2me | Theorems.hex_16.hex_d2.Thm_GroundTheory_Global_galFF_aeval
-- name    : GroundTheory.Global.galFF_aeval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:13.553234+00:00
-- url     : https://prove2.me/theorems/16d21f20-6d56-5633-8068-ea705a161e20
-- title:
--   Global: gal FF aeval
-- statement:
--   The Global construction uses the gal FF aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L56-L61

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (E : WeierstrassCurve F)

theorem GroundTheory.Global.galFF_aeval (g : Ω ≃ₐ[F] Ω) (p : Polynomial Ω) :
    galFF E g (aeval (genX (E.baseChange Ω)) p) =
      aeval (genX (E.baseChange Ω)) (p.map (g : Ω →+* Ω)) := by sorry
