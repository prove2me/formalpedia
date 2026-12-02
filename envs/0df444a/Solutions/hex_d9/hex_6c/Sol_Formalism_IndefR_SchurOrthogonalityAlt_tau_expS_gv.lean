-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.tau_expS_gv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:20:18.202063+00:00
-- url     : https://prove2.me/submissions/d8cab32a-c1f3-449a-8139-cdbcea7ad439

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_fe.hex_86.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_mem
import Theorems.hex_96.hex_b1.Thm_PI_KFinSmoothW_Gard_tau_gv
import Theorems.hex_6d.hex_74.Thm_PI_KFinSmoothW_Gard_umat_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (t : ℝ) (x : H) :
    τ (NormedSpace.exp (t • Z)) (gv ε τ Φ x) =
      ∫ h, Φ (NormedSpace.exp (t • -Z) * umat h) • τ (umat h) x ∂(muG ε) := by
  have e := Gard.tau_gv hτ Φ hΦ hΦc x (⟨expU Z t, expS_mem Z hZ t⟩ : UJ ε)
  have e2 : Jm ε * (umat (⟨expU Z t, expS_mem Z hZ t⟩ : UJ ε))ᴴ * Jm ε = NormedSpace.exp (t • -Z) := by
    rw [← Gard.umat_inv]
    rfl
  rw [e2] at e
  exact e
end Formalism.IndefR.SchurOrthogonalityAlt
