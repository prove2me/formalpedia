-- Prove2me | solution 1 for PI.OmLocU.SdB.sdVolH_of_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:29:24.507527+00:00
-- url     : https://prove2.me/submissions/57492f55-cc28-404a-8495-eca7d86b18c4

import Mathlib
import Definitions.hex_cb.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRSmulF
import Definitions.hex_41.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolWOfCond
import Theorems.hex_6b.hex_4a.Thm_PI_OmLocU_SdB_condV_of_all
import Theorems.hex_af.hex_4b.Thm_PI_OmLocU_SdB_dualH_of_perf
import Theorems.hex_e7.hex_5f.Thm_PI_OmLocU_SdB_idxPiH_std
import Theorems.hex_dc.hex_05.Thm_PI_OmLocU_sdVolH_of_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.SdB
theorem _root_.solution (a : ℕ) (hC : CondAllF) (hP : TrPerf σ J ψ v) :
    SdVolH σ J ψ v a := by
  intro hS
  exact sdVolH_of_pi σ J ψ v a (condV_of_all σ J ψ v hC) (dualH_of_perf σ J ψ v a hP)
    (idxPiH_std σ J ψ v a hS) hS
end PI.OmLocU.SdB
