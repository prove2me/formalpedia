-- Prove2me | Theorems.hex_41.hex_4e.Thm_GlobalTheory_SchrodingerUniq_chi_nsmul
-- name    : GlobalTheory.SchrodingerUniq.chi_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:48.327334+00:00
-- url     : https://prove2.me/theorems/414e1fdc-d618-523c-a0be-b6217094a6dd
-- title:
--   Schrodinger Uniq: chi nsmul
-- statement:
--   The Schrodinger Uniq construction uses the chi nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzDeterminedBySchrodingerThetaValues.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzDeterminedBySchrodingerThetaValues.lean#L24-L27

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

theorem GlobalTheory.SchrodingerUniq.chi_nsmul (hadd : ∀ y y' ξ, χ (y + y') ξ = χ y ξ * χ y' ξ) (hzero : ∀ ξ, χ 0 ξ = 1) (y : Y) (ξ : G) :
    ∀ m : ℕ, χ (m • y) ξ = χ y ξ ^ m
  := by sorry
