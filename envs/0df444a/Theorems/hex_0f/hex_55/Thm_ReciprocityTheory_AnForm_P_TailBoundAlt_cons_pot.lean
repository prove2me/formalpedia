-- Prove2me | Theorems.hex_0f.hex_55.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_cons_pot
-- name    : ReciprocityTheory.AnForm.P.TailBoundAlt.cons_pot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:41:48.885862+00:00
-- url     : https://prove2.me/theorems/0f55a577-cd80-5322-a3e4-e6ded28227a3
-- title:
--   Tail Bound Alt: cons pot
-- statement:
--   The Tail Bound Alt construction uses the cons pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundB.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundB.lean#L62-L68

import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt

theorem ReciprocityTheory.AnForm.P.TailBoundAlt.cons_pot {e : ℕ} {X : Type} [TopologicalSpace X] (_A : FinHolAtlas (e + 1) X)
    (p : LocPot X → Prop) (Q : LocPot X) (Φ : Fin e → LocPot X) (hQ : p Q) (hΦ : ∀ i, p (Φ i)) :
    ∀ i, p ((Fin.cons Q Φ : Fin (e + 1) → LocPot X) i) := by sorry
