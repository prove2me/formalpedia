-- Prove2me | Theorems.hex_01.hex_f3.Thm_GlobalTheory_CompanionTheory_QL_QIndex_BoxIndex_map_line
-- name    : GlobalTheory.CompanionTheory.QL.QIndex.BoxIndex.map_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T11:56:02.45999+00:00
-- url     : https://prove2.me/theorems/01f3c352-b8a4-4b16-a05b-9f73215e502a
-- title:
--   Box Index: map line
-- statement:
--   The Box Index construction uses the map line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RelIndexBoxLatticesProduct.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RelIndexBoxLatticesProduct.lean#L26-L34

import Mathlib
import Definitions.hex_e7.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemConjSub
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_37.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_IsArtinianRingKummerAdjoinRootQuotientRoot
import Definitions.hex_f8.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RelIndexBoxLatticesProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.QIndex
open scoped ComplexConjugate ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.QIndex GlobalTheory.CompanionTheory.QL.QIndex.BoxIndex
open GlobalTheory.CompanionTheory.QL.NormalisedValue GlobalTheory.CompanionTheory.SplitRow.IdxV
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.QL.QIndex.BoxIndex.map_line (O : Subring F) (e c : F) :
    (line O c).map (AddMonoidHom.mulLeft e) = line O (e * c) := by sorry
