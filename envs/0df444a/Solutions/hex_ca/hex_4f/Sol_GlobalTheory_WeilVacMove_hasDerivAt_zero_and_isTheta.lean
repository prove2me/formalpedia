-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.hasDerivAt_zero_and_isTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:30:47.075228+00:00
-- url     : https://prove2.me/submissions/3959e693-24bf-4678-812a-560abff35ecf

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_e3.hex_2d.Thm_GlobalTheory_WeilVacMove_hasDerivAt_exp_mul
import Theorems.hex_03.hex_5a.Thm_GlobalTheory_WeilVacMove_sm_deriv
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_WeilVacMove_exists_log
import Theorems.hex_99.hex_08.Thm_GlobalTheory_WeilVacMove_heisO_quasi
import Theorems.hex_43.hex_de.Thm_GlobalTheory_WeilVacMove_heisO_fix_of_real
import Theorems.hex_ab.hex_04.Thm_GlobalTheory_WeilVacMove_continuous_of_level
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_WeilVacMove_contDiff_phase
import Theorems.hex_9f.hex_d8.Thm_GlobalTheory_WeilVacMove_psi_sympl_line
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {L : ℝ →+ WO S T} (hL : Continuous L)
    (hL0 : ∀ t, (L t).map (finPart D) = 0) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    (∀ w, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f w) (dLine ψ S T L f w) 0) ∧
      IsThetaFunO ψ S T (dLine ψ S T L f) := by
  obtain ⟨θ, hθ⟩ := hψ.2.1
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨lam, hl, hlam⟩ := exists_log hψ
  have hsm := (smooth_iff_sm_and_real_lines D θ σ h T S).1
  have hline := (smooth_iff_sm_and_real_lines D θ σ h T S).2.1 L ⟨hL, hL0⟩
  have hfs := (hsm f).1 hf.smooth
  have hd : ∀ w, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f w) (phase lam S T (L 1) w * f w +
      fderiv ℝ (fun x => f (w + iotaW σ T S x)) 0 (piW θ T S (L 1))) 0 := by
    intro w
    have e : (fun t : ℝ => heisO ψ S T (L t) f w) = fun t : ℝ => Complex.exp (t * phase lam S T (L 1) w) *
        f (w + iotaW σ T S (t • piW θ T S (L 1))) := by
      funext t
      rw [heisO, psi_sympl_line hl hlam hL hL0, ← hline t]
    rw [e]
    exact hasDerivAt_exp_mul _ _ f hfs _ w
  have hs : Sm (iotaW σ T S) (dLine ψ S T L f) := by
    have e : dLine ψ S T L f = fun w => phase lam S T (L 1) w * f w +
        fderiv ℝ (fun x => f (w + iotaW σ T S x)) 0 (piW θ T S (L 1)) := funext fun w => (hd w).deriv
    rw [e]
    exact sm_deriv _ _ (contDiff_phase h hl _) f hfs _
  have hlev : ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u (dLine ψ S T L f) = dLine ψ S T L f := by
    obtain ⟨U, hU, h1⟩ := hf.level
    refine ⟨U, hU, fun u hu h0 => ?_⟩
    funext w
    have : (fun t => heisO ψ S T (L t) f w) = fun t => heisO ψ S T u (heisO ψ S T (L t) f) w := by
      funext t; rw [heisO_fix_of_real u _ h0 (hL0 t) f (h1 u hu h0)]
    conv_rhs => unfold dLine; rw [this]
    unfold dLine
    rw [heisO, ← deriv_const_mul_field]
    rfl
  refine ⟨fun w => (hd w).differentiableAt.hasDerivAt, fun γ w => ?_, hlev,
    continuous_of_level h hψ.1.1 _ hlev hs, (hsm _).2 hs⟩
  unfold dLine
  rw [← deriv_const_mul_field]
  congr 1
  funext t
  exact heisO_quasi ψ S T (L t) f hf.quasi γ w
end GlobalTheory.WeilVacMove
