-- Prove2me | Theorems.hex_3e.hex_fb.Thm_GlobalTheory_T_no_embedding_extension_closed
-- name    : GlobalTheory.T.no_embedding_extension_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:01:41.259678+00:00
-- url     : https://prove2.me/theorems/3efb3e81-7f2b-556e-a356-849520864570
-- title:
--   T: no embedding extension closed
-- statement:
--   The T construction uses the no embedding extension closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoEmbeddingExtensionClosedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoEmbeddingExtensionClosedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoEmbeddingExtensionClosed
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoEmbeddingExtensionClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.no_embedding_extension_closed : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O) (S : ShortComplex B.X.Modules), S.ShortExact → NoEmb B S.X₁ → NoEmb B S.X₃ → NoEmb B S.X₂ := by sorry
