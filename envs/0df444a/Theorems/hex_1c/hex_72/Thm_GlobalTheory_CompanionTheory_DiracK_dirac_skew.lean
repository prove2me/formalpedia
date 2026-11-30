-- Prove2me | Theorems.hex_1c.hex_72.Thm_GlobalTheory_CompanionTheory_DiracK_dirac_skew
-- name    : GlobalTheory.CompanionTheory.DiracK.dirac_skew
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:54.254804+00:00
-- url     : https://prove2.me/theorems/1c72d6d7-df25-58dd-88e9-57efcdb0454c
-- title:
--   Dirac K: dirac skew
-- statement:
--   The Dirac K construction uses the dirac skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L475-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L475-L497

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.DiracK.dirac_skew {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Fin n → Fin n → Module.End ℂ V) (c : Fin n → Fin n → Matrix ι ι ℂ)
    (hP : ∀ a b (x y : V), ⟪P a b x, y⟫_ℂ = -⟪x, P b a y⟫_ℂ) (hc : ∀ a b, (c a b)ᴴ = c b a) (x y : ι → V) :
    ∑ i, ⟪dirac P c x i, y i⟫_ℂ = -∑ i, ⟪x i, dirac P c y i⟫_ℂ := by sorry
