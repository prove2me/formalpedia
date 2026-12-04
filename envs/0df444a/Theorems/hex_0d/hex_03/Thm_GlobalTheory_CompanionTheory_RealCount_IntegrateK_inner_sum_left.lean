-- Prove2me | Theorems.hex_0d.hex_03.Thm_GlobalTheory_CompanionTheory_RealCount_IntegrateK_inner_sum_left
-- name    : GlobalTheory.CompanionTheory.RealCount.IntegrateK.inner_sum_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:21:05.857478+00:00
-- url     : https://prove2.me/theorems/0d034460-67dc-59b8-9102-dc1a6f2a2105
-- title:
--   Integrate K: inner sum left
-- statement:
--   The Integrate K construction uses the inner sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeUnitaryAction.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeUnitaryAction.lean#L41-L55

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_01.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExpSkewHermitian
import Definitions.hex_91.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.IntegrateK
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.IntegrateK.inner_sum_left {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Kf : Fin n → Fin n → Module.End ℂ V)
    (hs : ∀ a b (x y : V), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) (x y : V) :
    ⟪∑ a, ∑ b, X a b • Kf a b x, y⟫_ℂ = -⟪x, ∑ a, ∑ b, X a b • Kf a b y⟫_ℂ := by sorry
