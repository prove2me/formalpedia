-- Prove2me | Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
-- name    : PositivityTheory.PfBern.Assembly.subProj_subIncl_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:55:04.753946+00:00
-- url     : https://prove2.me/theorems/406c8843-a5c4-5ddc-9afe-496e607d8e03
-- title:
--   Assembly: sub Proj sub Incl left
-- statement:
--   The Assembly construction uses the sub Proj sub Incl left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/Assembly.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/Assembly.lean#L66-L68

import Mathlib
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_30.hex_be.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_TwKerLeComapOf
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Assembly
variable {G : Type} [Group G] {X D A B Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]

theorem PositivityTheory.PfBern.Assembly.subProj_subIncl_left {ρ : Representation ℂ G X} (S T : Subrepresentation ρ)
    (hc : IsCompl S.toSubmodule T.toSubmodule) (x : S.toSubmodule) : subProj S T hc (subIncl S x) = 0 := by sorry
