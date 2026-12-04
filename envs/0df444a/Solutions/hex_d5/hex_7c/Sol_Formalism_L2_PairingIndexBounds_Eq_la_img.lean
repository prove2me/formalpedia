-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.la_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:54.717185+00:00
-- url     : https://prove2.me/submissions/3c40c963-cad5-434b-9322-471d66bcedad

import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Theorems.hex_29.hex_82.Thm_Formalism_L2_PairingIndexBounds_Eq_yy_conj
import Theorems.hex_be.hex_c7.Thm_Formalism_L2_PairingIndexBounds_Eq_embV_conj
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h1 h2 h1' h2') (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) :
    imgLat ((phiL γ γ' h1 h2 h1' h2' : TaylorLogMetric.VC D N N' ≃ₗ[ℂ] TaylorLogMetric.VC D N N') : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N')
        (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L L') =
      TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (SDLat.smulLat γ L) (SDLat.smulLat γ' L') := by
  letI := D.host.cmStar
  unfold imgLat TaylorLogMetric.La
  rw [AddMonoidHom.map_closure]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨w, hw, A, hA, rfl⟩, rfl⟩
    refine ⟨w, hw, _, yy_conj γ γ' h1 hA, ?_⟩
    show phiL γ γ' h1 h2 h1' h2' (w • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc δ) A) = _
    rw [map_smul, embV_conj γ γ' h1 h2 h1' h2']
  · rintro ⟨w, hw, B, hB, rfl⟩
    have hs : star (star γ) * star γ = 1 := by rw [star_star]; exact h2
    have hA := yy_conj (star γ) (star γ') hs hB
    rw [← Formalism.BasicNotions.Examples₂.smulLat_mul, ← Formalism.BasicNotions.Examples₂.smulLat_mul, h1, h1', Formalism.BasicNotions.Examples₂.smulLat_one,
      Formalism.BasicNotions.Examples₂.smulLat_one, star_star] at hA
    refine ⟨_, ⟨w, hw, _, hA, rfl⟩, ?_⟩
    show phiL γ γ' h1 h2 h1' h2' (w • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc δ) _) = _
    rw [map_smul, ← embV_conj γ γ' h1 h2 h1' h2']
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2', Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
end Formalism.L2.PairingIndexBounds.Eq
