-- Prove2me | Theorems.hex_32.hex_40.Thm_GlobalTheory_ChernReg_holSpray_iterate_comp
-- name    : GlobalTheory.ChernReg.holSpray_iterate_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:04:57.154706+00:00
-- url     : https://prove2.me/theorems/32402fec-b236-5de2-bf04-a4a7f6c04a17
-- title:
--   Chern Reg: hol Spray iterate comp
-- statement:
--   The Chern Reg construction uses the hol Spray iterate comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChristoffelTransferBiholomorphic.lean#L15-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChristoffelTransferBiholomorphic.lean#L15-L71

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChristoffelTransferBiholomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.ChernReg.holSpray_iterate_comp (d : ℕ) (U U' : Set (V d)) (τ : V d → V d)
    (b b' : V d → Matrix (Fin d) (Fin d) ℂ) (hU : IsOpen U) (hU' : IsOpen U') (hτ : DifferentiableOn ℂ τ U)
    (hmap : Set.MapsTo τ U U')
    (hjet : ∀ n, ContDiffOn ℝ ∞ (jet b' n) (U' ×ˢ (Set.univ : Set (V d))))
    (htr : ∀ z ∈ U, ∀ ξ : V d, fderiv ℂ τ z (christoffel b z ξ) =
      christoffel b' (τ z) (fderiv ℂ τ z ξ) + fderiv ℂ (fderiv ℂ τ) z ξ ξ) :
    ∀ (n : ℕ), ∀ q ∈ U ×ˢ (Set.univ : Set (V d)),
      (holSpray b)^[n] (τ ∘ Prod.fst) q = jet b' n (τ q.1, fderiv ℂ τ q.1 q.2) := by sorry
