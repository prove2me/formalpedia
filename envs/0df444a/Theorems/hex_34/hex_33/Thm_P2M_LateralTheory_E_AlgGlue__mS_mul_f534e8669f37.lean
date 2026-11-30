-- Prove2me | Theorems.hex_34.hex_33.Thm_P2M_LateralTheory_E_AlgGlue__mS_mul_f534e8669f37
-- name    : P2M_LateralTheory_E_AlgGlue__mS_mul_f534e8669f37
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:50.720758+00:00
-- url     : https://prove2.me/theorems/34331a7b-c48a-5ad4-ade6-c6cd03127de5
-- title:
--   P2 M Lateral Theory E Alg Glue  m S mul f534e8669f37: P2 M Lateral Theory E Alg Glue  m S mul f534e8669f37
-- statement:
--   The P2 M Lateral Theory E Alg Glue  m S mul f534e8669f37 construction uses the P2 M Lateral Theory E Alg Glue  m S mul f534e8669f37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean#L10-L18

import Definitions.hex_89.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineZero
import Definitions.hex_46.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_NonunitCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.AlgGlue₂
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem P2M_LateralTheory_E_AlgGlue__mS_mul_f534e8669f37 (S : Subalgebra A K) {x b : K} (hx : x ∈ mS S) (hb : b ∈ S) : x * b ∈ mS S := by sorry

alias «LateralTheory».«E».«AlgGlue₂».«mS_mul» := P2M_LateralTheory_E_AlgGlue__mS_mul_f534e8669f37
