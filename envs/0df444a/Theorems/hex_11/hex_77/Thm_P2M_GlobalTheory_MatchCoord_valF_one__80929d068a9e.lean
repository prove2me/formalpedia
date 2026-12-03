-- Prove2me | Theorems.hex_11.hex_77.Thm_P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e
-- name    : P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:12:52.66849+00:00
-- url     : https://prove2.me/theorems/117701b5-040d-53d4-a62d-29972c64f29a
-- title:
--   P2 M Global Theory Match Coord val F one  80929d068a9e: P2 M Global Theory Match Coord val F one  80929d068a9e
-- statement:
--   The P2 M Global Theory Match Coord val F one  80929d068a9e construction uses the P2 M Global Theory Match Coord val F one  80929d068a9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L47-L47

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : Sp F ⟶ X} {U V : X.Opens}

theorem P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e (h : ⊤ ≤ x ⁻¹ᵁ U) : valF x U 1 = 1 := by sorry

alias «GlobalTheory».«MatchCoord».«valF_one'» := P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e
