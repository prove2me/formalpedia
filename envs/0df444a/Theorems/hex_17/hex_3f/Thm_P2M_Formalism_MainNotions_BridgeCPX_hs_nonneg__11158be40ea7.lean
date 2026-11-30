-- Prove2me | Theorems.hex_17.hex_3f.Thm_P2M_Formalism_MainNotions_BridgeCPX_hs_nonneg__11158be40ea7
-- name    : P2M_Formalism_MainNotions_BridgeCPX_hs_nonneg__11158be40ea7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:16.995312+00:00
-- url     : https://prove2.me/theorems/173f43e8-3052-52d9-8820-82abaee2277c
-- title:
--   P2 M Formalism Main Notions Bridge CPX hs nonneg  11158be40ea7: P2 M Formalism Main Notions Bridge CPX hs nonneg  11158be40ea7
-- statement:
--   The P2 M Formalism Main Notions Bridge CPX hs nonneg  11158be40ea7 construction uses the P2 M Formalism Main Notions Bridge CPX hs nonneg  11158be40ea7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L126-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L126-L126

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem P2M_Formalism_MainNotions_BridgeCPX_hs_nonneg__11158be40ea7 (g : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hs g := by sorry

alias «Formalism».«MainNotions».«BridgeCPX».«hs_nonneg'» := P2M_Formalism_MainNotions_BridgeCPX_hs_nonneg__11158be40ea7
