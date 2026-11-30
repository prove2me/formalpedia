-- Prove2me | Theorems.hex_16.hex_9a.Thm_Formalism_MainNotions_BridgeLemma_isDiffGen_of_agree
-- name    : Formalism.MainNotions.BridgeLemma.isDiffGen_of_agree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:41:53.411054+00:00
-- url     : https://prove2.me/theorems/169a3e71-9395-4944-8498-c1ddceb9ee7b
-- title:
--   Bridge Lemma: is Diff Gen of agree
-- statement:
--   The Bridge Lemma construction uses the is Diff Gen of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L456-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L456-L458

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.isDiffGen_of_agree (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h6 : adm6 D) (h7 : adm7 D) (p : PlF D) : IsDiffGen δ p := by sorry
