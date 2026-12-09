-- Prove2me | Theorems.hex_22.hex_1a.Thm_GlobalTheory_ChernReg_differentiableOn_jetsDeriv
-- name    : GlobalTheory.ChernReg.differentiableOn_jetsDeriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:09:36.301629+00:00
-- url     : https://prove2.me/theorems/221a4b0c-5348-50e8-bf7b-290e4f1039bc
-- title:
--   Chern Reg: differentiable On jets Deriv
-- statement:
--   The Chern Reg construction uses the differentiable On jets Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L76-L85

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}

theorem GlobalTheory.ChernReg.differentiableOn_jetsDeriv {m : ℕ} {G : (Fin (m + 1) → V d) → V d} {W : Set (Fin (m + 1) → V d)}
    (hW : IsOpen W) (hG : DifferentiableOn ℂ G W) :
    DifferentiableOn ℂ (jetsDeriv G) {x | (fun i : Fin (m + 1) => x i.castSucc) ∈ W} := by sorry
