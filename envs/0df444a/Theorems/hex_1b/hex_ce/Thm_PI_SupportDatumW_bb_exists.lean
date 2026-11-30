-- Prove2me | Theorems.hex_1b.hex_ce.Thm_PI_SupportDatumW_bb_exists
-- name    : PI.SupportDatumW.bb_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:53:28.325327+00:00
-- url     : https://prove2.me/theorems/1bce32b8-26b1-52c0-81e4-d6c11fe08eda
-- title:
--   Support Datum W: bb exists
-- statement:
--   The Support Datum W construction uses the bb exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ModKUnitMul.lean#L40-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ModKUnitMul.lean#L40-L61

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_8b.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ModKUnitMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.bb_exists {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E) {m : ℕ} (w : Loc.Pt E (m + 1)) (c : M.Cls m) (h : M.BB w c ≠ 0) :
    ∃ Z : M.Mat (m + 1), (Z.Z.map M.R.subtype).det = w.mat.det ∧
      Nonempty (M.Iso Z (Quotient.out c)) := by sorry
