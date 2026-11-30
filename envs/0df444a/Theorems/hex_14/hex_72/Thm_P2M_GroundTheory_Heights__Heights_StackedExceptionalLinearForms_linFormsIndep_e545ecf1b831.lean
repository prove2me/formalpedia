-- Prove2me | Theorems.hex_14.hex_72.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_linFormsIndep_e545ecf1b831
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_linFormsIndep_e545ecf1b831
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:41:19.15314+00:00
-- url     : https://prove2.me/theorems/1472de56-6be0-5c66-8e33-96e47d34d476
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms lin Forms Indep e545ecf1b831: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms lin Forms Indep e545ecf1b831
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms lin Forms Indep e545ecf1b831 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms lin Forms Indep e545ecf1b831 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinear.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinear.lean#L26-L45

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_e2.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearForms
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
  {k : Type} [Field k] {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
  {α : T → k} {M : T → Fin i → k}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_linFormsIndep_e545ecf1b831 (h : IsExcResidueData b b' α M) : LinFormsIndep M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearForms».«linFormsIndep» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_linFormsIndep_e545ecf1b831
