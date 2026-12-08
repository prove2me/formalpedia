-- Prove2me | Theorems.hex_3f.hex_5f.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_ker_phi
-- name    : GlobalTheory.CompanionTheory.IwJac.StepIdx.ker_phi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:26:35.94386+00:00
-- url     : https://prove2.me/theorems/3f5f251f-32d3-5903-900b-bfb6dcfd183d
-- title:
--   Step Idx: ker phi
-- statement:
--   The Step Idx construction uses the ker phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationRelIndexEqResidueCardPow.lean#L213-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationRelIndexEqResidueCardPow.lean#L213-L223

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwJac.StepIdx.ker_phi {ϖ : kˣ} (h : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) (d : ℕ) :
    (phi h hx d).ker = (filt ϖ x (d + 1)).subgroupOf (filt ϖ x d) := by sorry
