-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.VL.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:39.08755+00:00
-- url     : https://prove2.me/submissions/cd435aaa-6576-4fe6-993b-9397f36bb8f4

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_e4.hex_d9.Thm_Formalism_L2_SG_Pf_BH_VL_m_int
import Theorems.hex_74.hex_d3.Thm_Formalism_L2_SG_Pf_BH_VL_lie_haar_nilradical_eq_map_exp
import Theorems.hex_8a.hex_7b.Thm_Formalism_L2_SG_Pf_BH_VL_lintegral_lie_haar_nilradical
import Theorems.hex_d1.hex_89.Thm_Formalism_L2_SG_Pf_BH_VL_meas_ind_gen
import Theorems.hex_0d.hex_b6.Thm_P2M_Formalism_L2_SG_Pf_BH_VL_enn_sq__5ed2918588f8
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_SG_Pf_BH_rhoN
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
namespace Formalism.L2.SG.Pf.BH.VL
theorem _root_.solution (μb : Measure (Mt k r)) [SFinite μb] (c : Fin r → ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ n, ∫⁻ m, ∫⁻ n', ind c s n m n' ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1) ∂μb ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1) =
      ∫⁻ Y : Formalism.MainNotions.S.lieE (Nset k r), ∫⁻ Y' : Formalism.MainNotions.S.lieE (Nset k r),
        μb (expBall (k := k) (r := r) (Formalism.FourierDecayAlt.B2.UWb k r)
          (Real.sqrt (s ^ 2 - (‖Y‖ ^ 2 + 2 * ∑ a, ‖c a - 1‖ ^ 2) - ‖Y'‖ ^ 2))) := by
  have : SFinite (Formalism.MainNotions.S.haarLie (Nset k r) 1) := by rw [lie_haar_nilradical_eq_map_exp]; infer_instance

  have hswap : ∀ n : Mt k r, ∫⁻ m, ∫⁻ n', ind c s n m n' ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1) ∂μb =
      ∫⁻ n', ∫⁻ m, ind c s n m n' ∂μb ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1) := by
    intro n
    refine lintegral_lintegral_swap ?_
    exact (meas_ind_gen c s (f := fun _ : Mt k r × Mt k r => n) (g := fun p => p.1) (h := fun p => p.2)
      measurable_const measurable_fst measurable_snd).aemeasurable
  simp_rw [hswap]
  have hG : Measurable fun n : Mt k r => ∫⁻ n', ∫⁻ m, ind c s n m n' ∂μb ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1) := by
    have h3 : Measurable fun p : (Mt k r × Mt k r) × Mt k r => ind (k := k) (r := r) c s p.1.1 p.2 p.1.2 :=
      meas_ind_gen c s (f := fun p : (Mt k r × Mt k r) × Mt k r => p.1.1) (g := fun p => p.2) (h := fun p => p.1.2)
        measurable_fst.fst measurable_snd measurable_fst.snd
    exact h3.lintegral_prod_right'.lintegral_prod_right'
  rw [lintegral_lie_haar_nilradical _ hG]
  refine lintegral_congr fun Y => ?_
  have hG' : Measurable fun n' : Mt k r => ∫⁻ m, ind c s (expL k r (Nset k r) Y) m n' ∂μb := by
    have h2 : Measurable fun p : Mt k r × Mt k r => ind (k := k) (r := r) c s (expL k r (Nset k r) Y) p.2 p.1 :=
      meas_ind_gen c s (f := fun _ : Mt k r × Mt k r => expL k r (Nset k r) Y) (g := fun p => p.2) (h := fun p => p.1)
        measurable_const measurable_snd measurable_fst
    exact h2.lintegral_prod_right'
  rw [lintegral_lie_haar_nilradical _ hG']
  refine lintegral_congr fun Y' => ?_
  have hB : 0 ≤ 2 * ∑ a, ‖c a - 1‖ ^ 2 := by positivity
  have e : ∀ m : Mt k r, ind c s (expL k r (Nset k r) Y) m (expL k r (Nset k r) Y') =
      if ENNReal.ofReal (‖Y‖ ^ 2 + 2 * ∑ a, ‖c a - 1‖ ^ 2) + rhoS k r (Formalism.FourierDecayAlt.B2.UWb k r) m ^ 2 +
        ENNReal.ofReal (‖Y'‖ ^ 2) < ENNReal.ofReal (s ^ 2) then 1 else 0 := by
    intro m
    unfold ind Qf
    rw [rhoN k r Y, rhoN k r Y', enn_sq', enn_sq', ← ENNReal.ofReal_add (by positivity) hB]
  simp_rw [e]
  exact m_int μb hs (by positivity) (by positivity)
end Formalism.L2.SG.Pf.BH.VL
