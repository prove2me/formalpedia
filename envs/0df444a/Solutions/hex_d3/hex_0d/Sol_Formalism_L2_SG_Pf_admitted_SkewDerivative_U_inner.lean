-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.SkewDerivative.U_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:19.844194+00:00
-- url     : https://prove2.me/submissions/6de7cb60-c60c-4150-bd6d-1c3aca5ee276

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_b5.hex_24.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_U_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : IsURepOn (UJset ε) σ)
  (p : Fin n × Fin n) (hp : ε p.1 = ε p.2)
include hσ hp
namespace Formalism.L2.SG.Pf.admitted.SkewDerivative
theorem _root_.solution (t : ℝ) (u w : H) : ⟪σ (NormedSpace.exp ((t : ℂ) • gen ε p)) u,
    σ (NormedSpace.exp ((t : ℂ) • gen ε p)) w⟫_ℂ = ⟪u, w⟫_ℂ := by
  let L : H →ₗᵢ[ℂ] H :=
    { toLinearMap := (σ (NormedSpace.exp ((t : ℂ) • gen ε p)) : H →ₗ[ℂ] H)
      norm_map' := hσ.2.1 _ (U_mem σ hσ p hp t) }
  exact L.inner_map_map u w
end Formalism.L2.SG.Pf.admitted.SkewDerivative
