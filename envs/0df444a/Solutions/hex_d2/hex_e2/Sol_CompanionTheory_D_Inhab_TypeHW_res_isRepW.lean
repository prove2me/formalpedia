-- Prove2me | solution 1 for CompanionTheory.D.Inhab.TypeHW.res_isRepW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:28.835847+00:00
-- url     : https://prove2.me/submissions/618180ca-cfd7-4cdd-9e38-952b8ebed8d3

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Theorems.hex_1f.hex_ba.Thm_CompanionTheory_D_Inhab_TypeHW_res_coe
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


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
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeHW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
namespace CompanionTheory.D.Inhab.TypeHW
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {S : Submodule ℂ W} {π : Mx k r → (W →L[ℂ] W)}
    (hπ : IsRepW k r z π) (hS : ∀ h ∈ UWset k r z, ∀ v ∈ S, π h v ∈ S) : IsRepW k r z (res S π) := by
  refine ⟨⟨?_, fun a ha b hb => ?_⟩, ?_⟩
  · ext v
    rw [res_coe (hS 1 (Qx8.uw_one z)), hπ.1.1]; rfl
  · ext v
    have hab : ∀ v ∈ S, π (a * b) v ∈ S := fun v hv => by
      rw [hπ.1.2 a ha b hb]; exact hS a ha _ (hS b hb v hv)
    rw [res_coe hab, ContinuousLinearMap.comp_apply, res_coe (hS a ha), res_coe (hS b hb), hπ.1.2 a ha b hb]; rfl
  · exact continuousOn_const.clm_comp (hπ.2.clm_comp continuousOn_const)
end CompanionTheory.D.Inhab.TypeHW
