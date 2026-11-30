-- Prove2me | solution 1 for PI.FT.cont_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:45:55.653899+00:00
-- url     : https://prove2.me/submissions/b0bbb631-2ba2-4846-baed-d1bc75eebfd6

import Mathlib
import Definitions.hex_2c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameTransport_MemHFinInIff
import Definitions.hex_11.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameTransport_InstIsModTopTens
import Theorems.hex_28.hex_91.Thm_PI_FT_cont_sandwich
import Theorems.hex_d8.hex_4e.Thm_PI_FT_cont_HA_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FT
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
namespace PI.FT
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (h : HA R σ J) :
    Continuous (fun g : HA R σ J => h * g) := by
  have hid := (cont_HA_iff R (fun g : HA R σ J => g)).1 continuous_id
  refine (cont_HA_iff R (fun g : HA R σ J => h * g)).2 ⟨?_, ?_⟩
  · have h1 := cont_sandwich R (mt h) (1 : Matrix (Fin n) (Fin n) (R ⊗[F] E)) hid.1
    simp only [Matrix.mul_one] at h1
    exact h1
  · have h1 := cont_sandwich R (1 : Matrix (Fin n) (Fin n) (R ⊗[F] E)) (mtI h) hid.2
    simp only [Matrix.one_mul] at h1
    exact h1
end PI.FT
