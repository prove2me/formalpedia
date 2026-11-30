-- Prove2me | Theorems.hex_22.hex_16.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_corank_diag
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.corank_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:48.895074+00:00
-- url     : https://prove2.me/theorems/221607e9-6305-511e-91c9-e2dcbc986f9b
-- title:
--   Loc Dens Corank: corank diag
-- statement:
--   The Loc Dens Corank construction uses the corank diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/ResidueEqZeroIff.lean#L142-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/ResidueEqZeroIff.lean#L142-L158

import Mathlib
import Definitions.hex_52.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSTop
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_9c.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_ResidueEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open NumberField Formalism.MainNotions.S PI.UnitaryGroupMassFormula.CntFormula
open Classical ValuativeRel

theorem PI.UnitaryGroupMassFormula.LocDensCorank.corank_diag (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsDiscreteValuationRing 𝒪[F]] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι → 𝒪[F]) :
    Fintype.card ι -
        (Matrix.diagonal fun i => IsLocalRing.residue 𝒪[F] (a ((Fintype.equivFin ι).symm i))).rank =
      (Finset.univ.filter fun i => ϖ ∣ a i).card := by sorry
