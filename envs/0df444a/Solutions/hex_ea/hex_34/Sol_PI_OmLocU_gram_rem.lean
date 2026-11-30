-- Prove2me | solution 1 for PI.OmLocU.gram_rem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:21:01.666519+00:00
-- url     : https://prove2.me/submissions/c2eb3fac-0713-4572-bbb0-481cd65e94ec

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Theorems.hex_24.hex_d4.Thm_PI_OmLocU_crossM_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {R : Type} [CommRing R] [Algebra F R]
namespace PI.OmLocU
theorem _root_.solution {a : ℕ} (y Z W : Fin a → Fin n → R ⊗[F] E) :
    gramR R σ J (y + Z + W) - gramR R σ J (y + Z) -
        (gramR R σ J (y + W) - gramR R σ J y - gramR R σ J W) =
      crossM σ J Z W + gramR R σ J W := by
  rw [gramR_add σ J (y + Z) W, gramR_add σ J y W, crossM_add_left]
  abel
end PI.OmLocU
