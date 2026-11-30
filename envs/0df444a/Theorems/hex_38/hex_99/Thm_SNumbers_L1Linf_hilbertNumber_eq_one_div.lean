-- Prove2me | Theorems.hex_38.hex_99.Thm_SNumbers_L1Linf_hilbertNumber_eq_one_div
-- name    : SNumbers.L1Linf.hilbertNumber_eq_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T05:18:13.453685+00:00
-- url     : https://prove2.me/theorems/3899f730-891b-4b72-a7ed-8fe003eff0a0
-- title:
--   L1 Linf: hilbert Number eq one div
-- statement:
--   **The Hilbert numbers of the inclusion `I : ℓ₁ → ℓ_∞`:** `hₙ(I) = 1/(n+1)`.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/IdentityL1Linfty.lean#L681-L683
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/IdentityL1Linfty.lean#L681-L683

module
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
public import Definitions.hex_5e.hex_1b.Def_BasicResults_LittleGrothendieck
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Definitions.hex_7a.hex_16.Def_SNumbers_Examples_IdentityL1Linfty
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open SNumbers SNumbers.L1Linf
variable {𝕜 : Type*} [RCLike 𝕜]

theorem SNumbers.L1Linf.hilbertNumber_eq_one_div (n : ℕ) :
    hilbertNumber (incl : L1 𝕜 →L[𝕜] Linf 𝕜) n = (1 : ℝ) / (n + 1) := by sorry
