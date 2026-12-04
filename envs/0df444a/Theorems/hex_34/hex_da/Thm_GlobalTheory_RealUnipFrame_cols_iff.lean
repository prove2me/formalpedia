-- Prove2me | Theorems.hex_34.hex_da.Thm_GlobalTheory_RealUnipFrame_cols_iff
-- name    : GlobalTheory.RealUnipFrame.cols_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:04:46.735455+00:00
-- url     : https://prove2.me/theorems/34dab42b-bc13-56f7-b6f7-b8ac73db0ef9
-- title:
--   Real Unip Frame: cols iff
-- statement:
--   The Real Unip Frame construction uses the cols iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadical.lean#L52-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadical.lean#L52-L99

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentRealPlaceIffFrameUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealUnipFrame
variable {n ρ : ℕ}

theorem GlobalTheory.RealUnipFrame.cols_iff (f : Fin ρ → Fin n → ℂ) (d : Fin ρ → ℂ) (hd : ∀ a, d a ≠ 0) (N : Matrix (Fin n) (Fin n) ℂ) :
    (∃ T : Matrix (Fin ρ) (Fin ρ) ℂ, GlobalTheory.BesselChar.StrictUp T ∧
      N * Matrix.of (fun k a => d a * f a k) = Matrix.of (fun k a => d a * f a k) + Matrix.of (fun k a => d a * f a k) * T) ↔
    ∀ i : Fin ρ, (N - 1) *ᵥ f i ∈ Submodule.span ℂ (f '' {b | b.1 < i.1}) := by sorry
