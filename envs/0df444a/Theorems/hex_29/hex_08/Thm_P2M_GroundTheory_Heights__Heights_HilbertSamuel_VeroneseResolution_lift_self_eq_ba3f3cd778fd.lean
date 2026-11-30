-- Prove2me | Theorems.hex_29.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_lift_self_eq_ba3f3cd778fd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_lift_self_eq_ba3f3cd778fd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:02.585454+00:00
-- url     : https://prove2.me/theorems/2908fe3d-62bd-57d4-8e99-0eda247ac533
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution lift self eq ba3f3cd778fd: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution lift self eq ba3f3cd778fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution lift self eq ba3f3cd778fd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution lift self eq ba3f3cd778fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseResolution.lean#L258-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseResolution.lean#L258-L260

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_a4.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveVolume
import Definitions.hex_38.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set
  GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseResolution
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_lift_self_eq_ba3f3cd778fd (p : CP D) :
    lift p p = ((p.rep (chartIndex p))⁻¹ ^ 2) • Veronese.map D p.rep := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseResolution».«lift_self_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_lift_self_eq_ba3f3cd778fd
