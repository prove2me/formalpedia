-- Prove2me | Theorems.hex_3a.hex_3d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_QToolOpen_of_adm
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.Tools.QToolOpen_of_adm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:54.606403+00:00
-- url     : https://prove2.me/theorems/3a3dc05d-86ae-5eba-a85e-e453a7c2d668
-- title:
--   Tools: QTool Open of adm
-- statement:
--   The Tools construction uses the QTool Open of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L1022-L1028
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L1022-L1028

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.UnusedSlot80

theorem Formalism.MainNotions.CrystallineLiftingInputs.Tools.QToolOpen_of_adm (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h1 : Formalism.MainNotions.RamifiedCoefficientChains.adm1 D HW F Cm) (h6 : Formalism.MainNotions.RamifiedCoefficientChains.adm6 D HW F) (h11 : Formalism.MainNotions.RamifiedCoefficientChains.adm11 D)
    (hJ : Formalism.MainNotions.LiftingTheory.adm23 D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))] : QToolOpen ((HW l).W K 1 LL hg) := by sorry
