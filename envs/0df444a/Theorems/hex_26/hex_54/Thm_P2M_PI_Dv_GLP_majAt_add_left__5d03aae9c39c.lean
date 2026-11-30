-- Prove2me | Theorems.hex_26.hex_54.Thm_P2M_PI_Dv_GLP_majAt_add_left__5d03aae9c39c
-- name    : P2M_PI_Dv_GLP_majAt_add_left__5d03aae9c39c
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:11:44.036281+00:00
-- url     : https://prove2.me/theorems/2654cc0c-3006-430e-afbc-ed8a5927eddd
-- title:
--   P2 M PI Dv GLP maj At add left  5d03aae9c39c: P2 M PI Dv GLP maj At add left  5d03aae9c39c
-- statement:
--   The P2 M PI Dv GLP maj At add left  5d03aae9c39c construction uses the P2 M PI Dv GLP maj At add left  5d03aae9c39c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionLattices/MajAtZeroRight.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionLattices/MajAtZeroRight.lean#L28-L31

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_12.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_MajAtZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.GLP
open Formalism.HermitianLatticesTheory NumberField
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
  (v : InfinitePlace K)

theorem P2M_PI_Dv_GLP_majAt_add_left__5d03aae9c39c (x x' y : V) : majAt b X v (x + x') y = majAt b X v x y + majAt b X v x' y := by sorry

alias «PI».«Dv».«GLP».«majAt_add_left'» := P2M_PI_Dv_GLP_majAt_add_left__5d03aae9c39c
