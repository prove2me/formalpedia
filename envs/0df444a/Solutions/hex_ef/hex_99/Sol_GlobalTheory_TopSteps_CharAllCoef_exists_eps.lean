-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharAllCoef.exists_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:29:17.888035+00:00
-- url     : https://prove2.me/submissions/13b40767-375a-483c-a13e-a8a6d2e90e3a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantTwCoef
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharAllCoef
namespace GlobalTheory.TopSteps.CharAllCoef
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P) :
    ∃ χ : S.G → ℤ_[l]ˣ, Continuous χ ∧ ∀ g, (S.Γ.ε g : S.O) = algebraMap ℤ_[l] S.O (χ g) := by
  obtain ⟨χ, hχ, hc, -⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
  refine ⟨fun g => χ g, hc.comp continuous_subtype_val, fun g => ?_⟩
  apply Subtype.ext
  have h1 := S.hyp.2.1.2.2.2 g
  have h2 : ((P.PD S.K).χ g : ℚ_[l]) = (P.χQ g : ℚ_[l]) := P.PD_χ S.K g
  rw [h2, ← hχ] at h1
  exact h1
end GlobalTheory.TopSteps.CharAllCoef
