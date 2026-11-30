-- Prove2me | Theorems.hex_2a.hex_73.Thm_PI_UnitaryGroupMassFormula_CntFormula_UG_exists_ortho_unit
-- name    : PI.UnitaryGroupMassFormula.CntFormula.UG.exists_ortho_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:44:05.185923+00:00
-- url     : https://prove2.me/theorems/2a73cffe-bbf0-5bd2-86af-efb08796eb58
-- title:
--   UG: exists ortho unit
-- statement:
--   The UG construction uses the exists ortho unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ExistsIsomSelfDual.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ExistsIsomSelfDual.lean#L45-L49

import Mathlib
import Definitions.hex_68.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsIsomMove
import Definitions.hex_22.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsOrthogonalUnitVector
import Definitions.hex_39.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsIsomSelfDual
import Theorems.hex_4f.hex_82.Thm_UpperTheory_Reformulated_B_ExistsOrthogonalBasisWithUnitNorms_exists_ortho_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.UG
open Formalism.HermitianLattices.Ext.L3.WA
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {S : Subring K} {h : V →ₗ⋆[K] V →ₗ[K] K}

theorem PI.UnitaryGroupMassFormula.CntFormula.UG.exists_ortho_unit [FiniteDimensional K V] (hS : IsHermSemilocal S) (hs : h.IsSymm)
    (hnd : h.Nondegenerate) (hPU : PairUnit S h) {L : AddSubgroup V} (hL : IsSelfDualMod S h L) :
    ∃ x : Fin (finrank K V) → V, (∀ i, x i ∈ L) ∧ (∀ i j, i ≠ j → h (x i) (x j) = 0) ∧
      ∀ i, IsUnitIn S (h (x i) (x i)) := by sorry
