-- Prove2me | Theorems.hex_1b.hex_e7.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_vF_eq_emultiplicity
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.vF_eq_emultiplicity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:36:10.18781+00:00
-- url     : https://prove2.me/theorems/1be7eddb-fb1f-417d-83ec-42eefa6b6b58
-- title:
--   R6: v F eq emultiplicity
-- statement:
--   The R6 construction uses the v F eq emultiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/VFEqEmultiplicity.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/VFEqEmultiplicity.lean#L14-L27

import Mathlib
import Definitions.hex_b0.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanExists
import Definitions.hex_77.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_VFEqEmultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.vF_eq_emultiplicity {F : Type} [Field F] [NumberField F] (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime)
    (h0 : 𝔭 ≠ ⊥) (α : 𝓞 F) (hα : α ≠ 0) :
    ((vF 𝔭 α : ℕ) : ℕ∞) = emultiplicity 𝔭 (Ideal.span {α}) := by sorry
