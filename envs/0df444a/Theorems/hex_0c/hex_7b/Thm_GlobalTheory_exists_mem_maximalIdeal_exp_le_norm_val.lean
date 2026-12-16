-- Prove2me | Theorems.hex_0c.hex_7b.Thm_GlobalTheory_exists_mem_maximalIdeal_exp_le_norm_val
-- name    : GlobalTheory.exists_mem_maximalIdeal_exp_le_norm_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:00:20.820725+00:00
-- url     : https://prove2.me/theorems/0c7b802e-2d86-5b84-a265-3616ac247fb5
-- title:
--   Global Theory: exists mem maximal Ideal exp le norm val
-- statement:
--   The Global Theory construction uses the exists mem maximal Ideal exp le norm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemMaximalIdealExpLeNormVal.lean#L89-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemMaximalIdealExpLeNormVal.lean#L89-L143

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_25.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsAndLocalRegularity
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemNormWeightSumLeExpOfTest
import Definitions.hex_8f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemMaximalIdealExpLeNormVal
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory
open ShortVec

theorem GlobalTheory.exists_mem_maximalIdeal_exp_le_norm_val :
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω),
    IsNormalScheme M.Z → M.HasDiv S.th → S.HasTests → ∀ (z₁ : M.Z), IsClosed ({z₁} : Set M.Z) →
    ∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p), y (cPt p) = z₁ →
    (∀ a ∈ S.R, a ∈ M.O ((gPt p ≫ y) (IsLocalRing.closedPoint (PadicAlgCl p)))) → S.At M y y₀ →
    ∀ (τ : S.Test p y₀) (α : τ.X), (∀ v0, τ.q α ≤ τ.q (α + S.N • v0)) → 0 < τ.q α →
    ∃ h ∈ maximalIdeal (M.Z.presheaf.stalk z₁),
      Real.exp (-(τ.q α / S.N)) ≤ ‖M.val (gPt p ≫ y) (M.stalkHom z₁ h)‖ := by sorry
