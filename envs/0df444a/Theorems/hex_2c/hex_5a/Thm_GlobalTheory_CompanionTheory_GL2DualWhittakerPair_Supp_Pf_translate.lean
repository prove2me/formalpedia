-- Prove2me | Theorems.hex_2c.hex_5a.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_Pf_translate
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.Pf_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:54.554285+00:00
-- url     : https://prove2.me/theorems/2c5a31e4-3a41-5ce2-88f6-b34314e3f83f
-- title:
--   Supp: Pf translate
-- statement:
--   The Supp construction uses the Pf translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L139-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L139-L154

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

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.Pf_translate (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F)
    (l : Matrix (Fin 2) (Fin 2) F) (hinv : ∀ x, Φ (x + cat3 l 0) = Φ x)
    (M : Matrix (Fin 2) (Fin 2) F) :
    Pf Φ h z (M + z.val * l * ((tinv h)⁻¹ : GL (Fin 2) F).val) = Pf Φ h z M := by sorry
