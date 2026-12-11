-- Prove2me | Theorems.hex_34.hex_08.Thm_GlobalTheory_SiegelTor_isPrimitiveRoot_zetaAway
-- name    : GlobalTheory.SiegelTor.isPrimitiveRoot_zetaAway
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T21:33:26.003484+00:00
-- url     : https://prove2.me/theorems/3408e66e-c35e-557f-93cb-03b5f7448837
-- title:
--   Siegel Tor: is Primitive Root zeta Away
-- statement:
--   The Siegel Tor construction uses the is Primitive Root zeta Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycAwayHomComplex.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycAwayHomComplex.lean#L10-L11

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycAwayHomComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SiegelTor Polynomial
open GlobalTheory GlobalTheory.SiegelTor

theorem GlobalTheory.SiegelTor.isPrimitiveRoot_zetaAway {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (zetaAway N) N := by sorry
