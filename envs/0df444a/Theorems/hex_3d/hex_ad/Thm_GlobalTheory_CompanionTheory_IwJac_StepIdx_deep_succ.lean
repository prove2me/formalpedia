-- Prove2me | Theorems.hex_3d.hex_ad.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_deep_succ
-- name    : GlobalTheory.CompanionTheory.IwJac.StepIdx.deep_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:27:28.519784+00:00
-- url     : https://prove2.me/theorems/3dadcb9f-9a95-5b6e-b62e-747276b7f40b
-- title:
--   Step Idx: deep succ
-- statement:
--   The Step Idx construction uses the deep succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationRelIndexEqResidueCardPow.lean#L205-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationRelIndexEqResidueCardPow.lean#L205-L211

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

theorem GlobalTheory.CompanionTheory.IwJac.StepIdx.deep_succ {ϖ : kˣ} (h : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) {d : ℕ} (g : filt ϖ x d)
    (hg : phi h hx d g = 1) : Deep ϖ x (d + 1) g.1 := by sorry
