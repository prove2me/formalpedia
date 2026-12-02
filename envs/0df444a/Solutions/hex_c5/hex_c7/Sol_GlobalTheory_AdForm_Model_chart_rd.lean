-- Prove2me | solution 1 for GlobalTheory.AdForm.Model.chart_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:20:34.098839+00:00
-- url     : https://prove2.me/submissions/15c8537e-2dfc-45a0-92eb-a432d26ecdff

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Theorems.hex_a5.hex_a8.Thm_GlobalTheory_AdForm_Model_rdS_res
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word}
namespace GlobalTheory.AdForm.Model
theorem _root_.solution {i : ℕ} {hi : i ≤ D.R.m} (Q : Chart D u i hi) (θ : InfFam D)
    (ψ : (D.mem u).C.cls i → (D.mem u).C.Y i → ℂ) (Ψ) (hΨ : Ψ ∈ AdFun Q.K.lev (embT D))
    (hψ : ∀ c z, ψ (Q.inc c) (Q.eY.symm z) = Ψ (Q.K.y c) z) (y : (D.mem u).C.Y i) (g : GA D (D.sp.X i)) :
    Q.rd θ ψ y g = Ψ ⟨finGL _ (rankN D i hi) g, finGL_mem _ (rankN D i hi) g⟩ (trFr θ _ (rankN D i hi) g (Q.eY y)) := by
  have e : (fun c z => ψ (Q.inc c) (Q.eY.symm z)) = fun c => Ψ (Q.K.y c) := by funext c z; exact hψ c z
  rw [Chart.rd, e]
  exact rdS_res θ _ (rankN D i hi) Q.K.lev Q.K.y Q.K.y_bij.2 Ψ hΨ _ g
end GlobalTheory.AdForm.Model
