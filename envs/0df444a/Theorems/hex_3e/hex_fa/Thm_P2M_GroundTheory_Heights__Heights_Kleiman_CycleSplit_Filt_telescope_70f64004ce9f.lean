-- Prove2me | Theorems.hex_3e.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_telescope_70f64004ce9f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_telescope_70f64004ce9f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:20.429138+00:00
-- url     : https://prove2.me/theorems/3efae373-4634-5129-a07b-4fce10d993df
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt telescope 70f64004ce9f: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt telescope 70f64004ce9f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt telescope 70f64004ce9f construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt telescope 70f64004ce9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitFilt.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitFilt.lean#L16-L28

import Mathlib
import Definitions.hex_aa.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsCycleSplitFilt
import Definitions.hex_f1.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitFiltStepSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplit
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
import Definitions.hex_c1.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_telescope_70f64004ce9f : ∀ {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ),
    (∀ l : Fin n, a l.castSucc = a l.succ + b l) → a 0 = a (Fin.last n) + ∑ l, b l
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«Filt».«telescope» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_telescope_70f64004ce9f
