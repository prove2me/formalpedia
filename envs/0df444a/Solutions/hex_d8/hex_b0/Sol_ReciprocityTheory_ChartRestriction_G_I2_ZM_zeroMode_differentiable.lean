-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.zeroMode_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:12:26.495274+00:00
-- url     : https://prove2.me/submissions/3f4310cc-59c6-483b-a36f-d53a8397d6b4

import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Theorems.hex_8c.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_box_int_differentiable
import Theorems.hex_7a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_tb_continuous
import Theorems.hex_0d.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_eq_fiber_integral
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1) :
    Differentiable ℂ (zmC hI s 0) := by
  have hz : ∀ k, Differentiable ℂ (fun v : Vsp X.dim => Col.z (IR I) k v) := by
    intro k
    unfold Col.z Hf
    exact Differentiable.fun_sum fun i _ =>
      ((EuclideanSpace.proj i : Vsp X.dim →L[ℂ] ℂ).differentiable).mul_const _
  have hS : Differentiable ℂ (fun v => Col.S (IR I) v) := by
    unfold Col.S
    exact Differentiable.fun_sum fun k _ => (hz k).pow 2
  have hG : Differentiable ℂ (zmG I s) := by
    unfold zmG
    exact (hs.1.comp (differentiable_pi.2 fun _ => differentiable_id)).mul
      ((differentiable_const _).mul hS).cexp
  rw [zeroMode_eq_fiber_integral hI s]
  exact tof_box_int_differentiable hG (tb_continuous hI)
end ReciprocityTheory.ChartRestriction.G.I2.ZM
