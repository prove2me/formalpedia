-- Prove2me | Theorems.hex_00.hex_e3.Thm_GlobalTheory_CechPer_isReg_of_isReg_sub
-- name    : GlobalTheory.CechPer.isReg_of_isReg_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:49:30.729917+00:00
-- url     : https://prove2.me/theorems/00e3e3c6-caa4-5040-8224-c1a9097c2018
-- title:
--   Cech Per: is Reg of is Reg sub
-- statement:
--   The Cech Per construction uses the is Reg of is Reg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfPeriodicRegularDifferencesRatioCover.lean#L13-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfPeriodicRegularDifferencesRatioCover.lean#L13-L53

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_4e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqRegularValueBasicOpenStatement
import Definitions.hex_35.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularPeriodicRatioCoverFamiliesStatement
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfPeriodicRegularDifferencesRatioCover
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.isReg_of_isReg_sub : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (n : ℕ) (W : Fin n → A.left.Opens) (r : ∀ k, Fin n → Γ(A.left, W k)), IsRatioCover u.ex W r → ∀ (h : Fin n → (Fin g → ℂ) → ℂ), (∀ k, DifferentiableOn ℂ (h k) (pre u.ex (W k))) → (∀ k (l : u.Λ), ∀ z ∈ pre u.ex (W k), h k (z + l) = h k z) → (∀ k j, IsReg u.ex (W k ⊓ W j) (h k - h j)) → ∀ k, IsReg u.ex (W k) (h k) := by sorry
