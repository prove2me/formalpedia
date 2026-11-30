-- Prove2me | Theorems.hex_22.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.yc_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:45.56688+00:00
-- url     : https://prove2.me/theorems/22ef5c95-c1e1-5442-ba66-977d7860126a
-- title:
--   Rows Mass W: yc mem
-- statement:
--   The Rows Mass W construction uses the yc mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L329-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L329-L339

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.yc_mem {Λ₁ Λ₂ : Submodule (𝓞 D.host.E) (VS D).V} {f₂ : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ₂ f₂) (hu₁ : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ₁)
    (hu₂ : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ₂) (hX : ∀ x, x ∈ Λ₂ → x ∈ F0.X → x ∈ Λ₁)
    {w : (VS D).V} (hw : w ∈ Λ₁) : ycL F0 f₂ w ∈ Λ₂ := by sorry
