-- Prove2me | Theorems.hex_17.hex_da.Thm_UpperTheory_Prune_bkExt_holds
-- name    : UpperTheory.Prune.bkExt_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:07.890565+00:00
-- url     : https://prove2.me/theorems/17da65c4-0357-5dd2-b61b-2181862f50ff
-- title:
--   Prune: bk Ext holds
-- statement:
--   The Prune construction uses the bk Ext holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/BlochKatoExtensions/BkExtHolds.lean#L126-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/BlochKatoExtensions/BkExtHolds.lean#L126-L148

import Mathlib
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionRuleStmt
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_BkExtHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing

theorem UpperTheory.Prune.bkExt_holds :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.LocalSituation.adm9 D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL) (h5 : 5 ≤ l) (e) (he : UnitGen ((HW l).W K 1 LL h.2.2) e),
    BKExt ((HW l).W K 1 LL h.2.2) e := by sorry
