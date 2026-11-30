-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.rhs_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:00.529605+00:00
-- url     : https://prove2.me/submissions/00e2f1de-3d63-47de-9a30-4706a6fe18fb

import Mathlib
import Definitions.hex_8b.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHR
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_bc.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHRA
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.BH
theorem _root_.solution (hW : Sandwich) (k r : ℕ) (μb : Measure (Mt k r))
    (hμb : IsGaugeOn (Formalism.FourierDecayAlt.B2.UWb k r) μb) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      Vol k r μb ((1 - ε) * ρ) ≤ rhs k r μb ((wBall k r ρ).indicator 1) ∧
      rhs k r μb ((wBall k r ρ).indicator 1) ≤ Vol k r μb ((1 + ε) * ρ) := by
  obtain ⟨δ, hδ, hW'⟩ := hW k r ε hε0 hε1
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  have hN : ∀ᵐ x ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1), Matrix.of x ∈ Nset k r :=
    ae_iff.2 (Formalism.MainNotions.BridgeCSB.haarLieN k r 1 one_ne_zero ENNReal.one_ne_top).2.2.1
  have hB : ∀ᵐ x ∂μb, Matrix.of x ∈ Formalism.FourierDecayAlt.B2.UWb k r := ae_iff.2 hμb.1.2.2.1
  constructor
  · unfold Vol rhs
    refine lintegral_mono fun c => mul_le_mul_of_nonneg_left ?_ (zero_le)
    refine lintegral_mono_ae (hN.mono fun n hn => ?_)
    refine lintegral_mono_ae (hB.mono fun m hm => ?_)
    refine lintegral_mono_ae (hN.mono fun n' hn' => ?_)
    split_ifs with hQ
    · have hx : (fun i j => (Matrix.of n * bigCell k r c 1 * Matrix.of m * (Matrix.of n')⁻¹) i j : Mt k r) ∈
          wBall k r ρ := (hW' ρ hρ hρδ n c m n' hn hm hn').2 hQ
      rw [Set.indicator_apply, if_pos hx, Pi.one_apply]
    · exact zero_le
  · unfold Vol rhs
    refine lintegral_mono fun c => mul_le_mul_of_nonneg_left ?_ (zero_le)
    refine lintegral_mono_ae (hN.mono fun n hn => ?_)
    refine lintegral_mono_ae (hB.mono fun m hm => ?_)
    refine lintegral_mono_ae (hN.mono fun n' hn' => ?_)
    by_cases hx : (fun i j => (Matrix.of n * bigCell k r c 1 * Matrix.of m * (Matrix.of n')⁻¹) i j : Mt k r) ∈
        wBall k r ρ
    · have hQ := (hW' ρ hρ hρδ n c m n' hn hm hn').1 hx
      rw [Set.indicator_apply, if_pos hx, Pi.one_apply, if_pos hQ]
    · rw [Set.indicator_apply, if_neg hx]
      exact zero_le
end Formalism.L2.SG.Pf.BH
