-- Prove2me | Theorems.hex_1c.hex_3e.Thm_GlobalTheory_CompanionTheory_CellCongr_levR_apply
-- name    : GlobalTheory.CompanionTheory.CellCongr.levR_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:03:58.042613+00:00
-- url     : https://prove2.me/theorems/1c3ee925-3b3b-5150-8115-fe2ef64a9037
-- title:
--   Cell Congr: lev R apply
-- statement:
--   The Cell Congr construction uses the lev R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean#L148-L152

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.EmptyFirstBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellCongr
open Matrix
variable {R : Type} [CommRing R] {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] [LinearOrder α]
  {d d' : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Fintype (d' a)]
  [∀ a, DecidableEq (d' a)]

theorem GlobalTheory.CompanionTheory.CellCongr.levR_apply (h : ∀ a, d a ≃ d' a) (t : Levi R d) (a : α) (i j : d a) :
    (levR R h t a : Matrix (d' a) (d' a) R) (h a i) (h a j) = (t a : Matrix (d a) (d a) R) i j := by sorry
