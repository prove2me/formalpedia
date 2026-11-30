-- Prove2me | Theorems.hex_19.hex_eb.Thm_Formalism_L2_SG_Pf_BH_VL_pt_bound
-- name    : Formalism.L2.SG.Pf.BH.VL.pt_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:16.798403+00:00
-- url     : https://prove2.me/theorems/19ebfb4f-e6c9-5be9-8820-e8ea491aa20e
-- title:
--   VL: pt bound
-- statement:
--   The VL construction uses the pt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L279-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L279-L326

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.BH.VL.pt_bound {μb : Measure (Mt k r)} {ε δg δc s : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hg : ∀ t : ℝ, 0 ≤ t → t < δg →
      μb (expBall (k := k) (r := r) (Formalism.FourierDecayAlt.B2.UWb k r) t) ≤
        ENNReal.ofReal (1 + ε) * volume (Metric.ball (0 : Formalism.MainNotions.S.lieE (Formalism.FourierDecayAlt.B2.UWb k r)) t) ∧
      ENNReal.ofReal (1 - ε) * volume (Metric.ball (0 : Formalism.MainNotions.S.lieE (Formalism.FourierDecayAlt.B2.UWb k r)) t) ≤
        μb (expBall (k := k) (r := r) (Formalism.FourierDecayAlt.B2.UWb k r) t))
    (hc : ∀ c : Fin r → ℂ, 2 * ∑ a, ‖c a - 1‖ ^ 2 < δc ^ 2 → |Formalism.FourierDecayAlt.B2.cWeight k r c - 1| < ε)
    (hs : 0 < s) (hsg : s < δg) (hsc : s < δc) (c : Fin r → ℂ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal (Formalism.FourierDecayAlt.B2.cWeight k r c) *
        μb (expBall (k := k) (r := r) (Formalism.FourierDecayAlt.B2.UWb k r) (Real.sqrt (s ^ 2 - (u + 2 * ∑ a, ‖c a - 1‖ ^ 2) - v)))
      ≤ ENNReal.ofReal ((1 + ε) ^ 2) *
        volume (Metric.ball (0 : Formalism.MainNotions.S.lieE (Formalism.FourierDecayAlt.B2.UWb k r))
          (Real.sqrt (s ^ 2 - (u + 2 * ∑ a, ‖c a - 1‖ ^ 2) - v))) ∧
    ENNReal.ofReal ((1 - ε) ^ 2) *
        volume (Metric.ball (0 : Formalism.MainNotions.S.lieE (Formalism.FourierDecayAlt.B2.UWb k r))
          (Real.sqrt (s ^ 2 - (u + 2 * ∑ a, ‖c a - 1‖ ^ 2) - v)))
      ≤ ENNReal.ofReal (Formalism.FourierDecayAlt.B2.cWeight k r c) *
        μb (expBall (k := k) (r := r) (Formalism.FourierDecayAlt.B2.UWb k r) (Real.sqrt (s ^ 2 - (u + 2 * ∑ a, ‖c a - 1‖ ^ 2) - v))) := by sorry
