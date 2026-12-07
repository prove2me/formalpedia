-- Prove2me | Theorems.hex_02.hex_d6.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_char_eq_one_of_Rpart_ne
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.char_eq_one_of_Rpart_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:08.282666+00:00
-- url     : https://prove2.me/theorems/02d676b5-fc55-5d78-9686-ea5230331dab
-- title:
--   Supp: char eq one of Rpart ne
-- statement:
--   The Supp construction uses the char eq one of Rpart ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L117-L129

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.char_eq_one_of_Rpart_ne (ψ : AddChar F Circle) (p : Matrix (Fin 2) (Fin 2) F → ℂ)
    (T : Matrix (Fin 2) (Fin 2) F) (hp : ∀ M, p (M + T) = p M) (hne : Rpart ψ p ≠ 0) :
    ψ (T 0 1 + T 1 0) = 1 := by sorry
