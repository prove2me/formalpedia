-- Prove2me | Theorems.hex_08.hex_17.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_diag_red
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.diag_red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:32.519997+00:00
-- url     : https://prove2.me/theorems/08170ad0-e9f4-5aee-b5a6-53be7e446087
-- title:
--   Loc Dens Corank: diag red
-- statement:
--   The Loc Dens Corank construction uses the diag red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/ResidueEqZeroIff.lean#L118-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/ResidueEqZeroIff.lean#L118-L135

import Mathlib
import Definitions.hex_52.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSTop
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_9c.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_ResidueEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem PI.UnitaryGroupMassFormula.LocDensCorank.diag_red (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    (e : E ≃ₐ[F] F × F) (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → 𝒪[F]) :
    (Matrix.of fun i j => resF F ((e ((Matrix.diagonal fun i => algebraMap F E (a i : F))
        ((Fintype.equivFin ι).symm j) ((Fintype.equivFin ι).symm i))).1) :
      Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝓀[F]) =
      Matrix.diagonal fun i => IsLocalRing.residue 𝒪[F] (a ((Fintype.equivFin ι).symm i)) := by sorry
