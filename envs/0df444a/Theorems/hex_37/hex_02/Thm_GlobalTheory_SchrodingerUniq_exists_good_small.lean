-- Prove2me | Theorems.hex_37.hex_02.Thm_GlobalTheory_SchrodingerUniq_exists_good_small
-- name    : GlobalTheory.SchrodingerUniq.exists_good_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:22.376249+00:00
-- url     : https://prove2.me/theorems/37025546-4ce4-5226-80c8-19df140115af
-- title:
--   Schrodinger Uniq: exists good small
-- statement:
--   The Schrodinger Uniq construction uses the exists good small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzDeterminedBySchrodingerThetaValues.lean#L80-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzDeterminedBySchrodingerThetaValues.lean#L80-L111

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.SchrodingerUniq
variable {G Y : Type} [AddCommGroup G] [AddCommGroup Y] (χ : Y → G → ℂ)
variable (c : G → ℂ)
variable {χ c}

theorem GlobalTheory.SchrodingerUniq.exists_good_small (hnorm : ∀ y ξ, ‖χ y ξ‖ = 1) (hadd : ∀ y y' ξ, χ (y + y') ξ = χ y ξ * χ y' ξ)
    (hzero : ∀ ξ, χ 0 ξ = 1) (h0 : ∀ y, χ y 0 = 1) (hsep : ∀ ξ, ξ ≠ 0 → ∃ y, χ y ξ ≠ 1)
    (hc : Summable fun ξ => ‖c ξ‖) (h1 : Good χ c fun _ => 1) :
    ∀ (T : Finset G), (0 : G) ∉ T → ∀ ε > 0, ∃ a, Good χ c a ∧ ∀ ξ ∈ T, ‖a ξ‖ ≤ ε := by sorry
