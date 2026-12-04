-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBO.waveG_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:11:24.940623+00:00
-- url     : https://prove2.me/submissions/9abf7a91-8511-4ad7-8b41-684adacf4b0f

import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_b3.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormWaveMDiff
import Theorems.hex_9f.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBO_fsv_mul_fsv
import Theorems.hex_80.hex_07.Thm_Formalism_FourierDecayAlt_P_PBO_uInv_comp
import Theorems.hex_d2.hex_d2.Thm_Formalism_FourierDecayAlt_P_PBO_uInv_smulFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
open scoped ComplexConjugate
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBO
theorem _root_.solution (Bs : B.RealPlaceData k ρ Wp Wq) (s σ : ℂ) (w : List C.Letter)
    (x : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) :
    KB.waveG Bs s w (KB.waveG Bs σ w x) = KB.waveG Bs (s + σ) w x := by
  have e : KB.waveG Bs σ w x = fun e g => P5.fsv σ (Dmin k ρ Bs.z Bs.z' g ⟨1, by omega⟩) • KB.uInv σ w x e g := rfl
  funext e' g
  rw [e]
  show P5.fsv s (Dmin k ρ Bs.z Bs.z' g ⟨1, by omega⟩) •
      KB.uInv s w (fun e g => P5.fsv σ (Dmin k ρ Bs.z Bs.z' g ⟨1, by omega⟩) • KB.uInv σ w x e g) e' g =
    P5.fsv (s + σ) (Dmin k ρ Bs.z Bs.z' g ⟨1, by omega⟩) • KB.uInv (s + σ) w x e' g
  rw [uInv_smulFun, uInv_comp, smul_smul, fsv_mul_fsv]
end Formalism.FourierDecayAlt.P.PBO
