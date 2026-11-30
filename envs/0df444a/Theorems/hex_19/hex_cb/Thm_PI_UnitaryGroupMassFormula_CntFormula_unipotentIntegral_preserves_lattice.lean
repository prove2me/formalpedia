-- Prove2me | Theorems.hex_19.hex_cb.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotentIntegral_preserves_lattice
-- name    : PI.UnitaryGroupMassFormula.CntFormula.unipotentIntegral_preserves_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:06.298133+00:00
-- url     : https://prove2.me/theorems/19cbe243-74b8-541d-8b35-24fb323f9738
-- title:
--   Cnt Formula: unipotent Integral preserves lattice
-- statement:
--   The Cnt Formula construction uses the unipotent Integral preserves lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean#L96-L103

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.unipotentIntegral_preserves_lattice (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ N0 F0 Λ)
    {v : (VS D).V} (hv : v ∈ Λ) : n v ∈ Λ := by sorry
