-- Prove2me | Theorems.hex_3d.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_MatchPow_dcos_right__855ba563db7d
-- name    : P2M_GlobalTheory_CompanionTheory_MatchPow_dcos_right__855ba563db7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:09:19.970648+00:00
-- url     : https://prove2.me/theorems/3d625037-263a-58f0-bf9c-3c9ffc521262
-- title:
--   P2 M Global Theory Companion Theory Match Pow dcos right  855ba563db7d: P2 M Global Theory Companion Theory Match Pow dcos right  855ba563db7d
-- statement:
--   The P2 M Global Theory Companion Theory Match Pow dcos right  855ba563db7d construction uses the P2 M Global Theory Companion Theory Match Pow dcos right  855ba563db7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingTransferOf.lean#L241-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingTransferOf.lean#L241-L251

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_CompanionTheory_MatchPow_dcos_right__855ba563db7d {n : ℕ} {w : Pl E} (t : GLw n w) {i : GLw n w} (hi : i ∈ iwGL n w) (g : GLw n w) :
    dcos n w t (g * i) = dcos n w t g := by sorry

alias «GlobalTheory».«CompanionTheory».«MatchPow».«dcos_right'» := P2M_GlobalTheory_CompanionTheory_MatchPow_dcos_right__855ba563db7d
