-- Prove2me | solution 1 for P2M_PI_OmLocU_fibU__of_onto_9911ec6bbaae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:46:15.298126+00:00
-- url     : https://prove2.me/submissions/f47e8ddd-69ea-4b0f-8da3-ff0f34706a52

import Mathlib
import Definitions.hex_3f.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_FibTop
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
import Definitions.hex_30.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmLocUOfOnto
import Theorems.hex_4f.hex_4c.Thm_P2M_PI_OmLocU_fibU__of_hens_7bf118a26f62
import Theorems.hex_0d.hex_6b.Thm_PI_OmLocU_fibHens_of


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (h : HensOnto σ J v Λ ψ a Y) :
    FibU' σ J ψ v Λ a Y :=
  fibU'_of_hens σ J ψ v Λ a Y (fibHens_of σ J v Λ ψ a Y h)
end PI.OmLocU
