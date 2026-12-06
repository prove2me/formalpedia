-- Prove2me | Theorems.hex_48.hex_61.Thm_GlobalTheory_LocDiffGen_dual_glob
-- name    : GlobalTheory.LocDiffGen.dual_glob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:39:53.916997+00:00
-- url     : https://prove2.me/theorems/48614683-dfdc-5c34-87ee-43ebdf17759c
-- title:
--   Loc Diff Gen: dual glob
-- statement:
--   The Loc Diff Gen construction uses the dual glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanDifferentEqLocalGenerator.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanDifferentEqLocalGenerator.lean#L74-L80

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_b1.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_PsiTower
import Definitions.hex_dc.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_AddCharKernel
import Definitions.hex_76.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDeltaC
import Definitions.hex_b3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDifferentEqLocalGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
open GlobalTheory GlobalTheory.LocDiffGen
variable {D : D7}

theorem GlobalTheory.LocDiffGen.dual_glob (Z : LocDat D) (p : PlF D) (t : D.host.F)
    (ht : ∀ a : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (t * a) = n) :
    Z.δ p * (D.s.atP p).ιF t ∈ 𝒪[(D.s.atP p).Fp] := by sorry
