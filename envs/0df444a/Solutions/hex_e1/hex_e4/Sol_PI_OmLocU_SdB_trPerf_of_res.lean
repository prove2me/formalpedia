-- Prove2me | solution 1 for PI.OmLocU.SdB.trPerf_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:30:51.510645+00:00
-- url     : https://prove2.me/submissions/1d5b5903-6a0a-482e-82a1-e3639ea164da

import Mathlib
import Definitions.hex_c0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TraceEqAdd
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Definitions.hex_1b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_EtaVCases
import Definitions.hex_11.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TrPerfOfRes
import Theorems.hex_a3.hex_c9.Thm_PI_OmLocU_SdB_mem_of_theta
import Theorems.hex_a3.hex_e9.Thm_PI_OmLocU_NormOneUnitFixedPoints_exists_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
private theorem exists_isUnif' : ∃ ϖ : Fv F v, IsUnif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  refine ⟨(π : Fv F v), ?_⟩
  unfold IsUnif
  rw [HeightOneSpectrum.adicCompletion.valued_coe, hπ]
  rfl
end PI.OmLocU.SdB
end
end

set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.SdB
theorem _root_.solution (hR : Red.ResAlg σ J ψ v) : TrPerf σ J ψ v := by
  intro hstd hun z hz
  have hcm : IsCMExt F E σ := hstd.1
  obtain ⟨ϖ, hϖ⟩ := exists_isUnif' v
  obtain ⟨θ, hθ, hnd⟩ := NormOneUnitFixedPoints.exists_theta σ J ψ v hR hstd hun hϖ
  exact mem_of_theta σ v hcm hϖ θ hθ hnd z hz
end PI.OmLocU.SdB
