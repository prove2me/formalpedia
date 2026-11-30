-- Prove2me | Theorems.hex_40.hex_d4.Thm_UpperTheory_Gal_Gen_triMat_pf
-- name    : UpperTheory.Gal.Gen.triMat_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:22:11.361148+00:00
-- url     : https://prove2.me/theorems/40d4ad9e-3a42-433c-a62c-07da594ce8d9
-- title:
--   Gen: tri Mat pf
-- statement:
--   The Gen construction uses the tri Mat pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/TriMat.lean#L22-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/TriMat.lean#L22-L64

import Mathlib
import Definitions.hex_00.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GroupDetAlt
import Definitions.hex_18.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_TriMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.Gen

theorem UpperTheory.Gal.Gen.triMat_pf :
    UpperTheory.Gal.Gen.Flag → UpperTheory.Gal.Gen.TriMat := by sorry
