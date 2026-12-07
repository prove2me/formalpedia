-- Prove2me | solution 2 for GlobalTheory.TwU.KerMove.TT_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:08:56.514168+00:00
-- url     : https://prove2.me/submissions/322e0262-fa05-4bdd-911c-d8777abc99f7

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_b8.hex_7e.Thm_GlobalTheory_TwU_KerMove_laV_RR
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E) (he : e * star e = 1)
    (he' : e' * star e' = 1) (M₁ M : Submodule (𝓞 D.host.E) (Formalism.L2.Col.HomE D.host.E a b))
    (hM : ∀ x ∈ M₁, RR e e' x ∈ M) (hM' : ∀ x ∈ M, RR (star e) (star e') x ∈ M₁) (v : TaylorLogMetric.VC D a b) :
    TT cc δ e e' he he' v ∈ laV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ M ↔
      v ∈ laV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ M₁ := by
  constructor
  · intro h
    have h1 := laV_RR (cc := cc) (star e) (star e') M M₁ hM' _ h
    have h2 : tPull D (TaylorLogMetric.tor0 D cc δ) (star e) (star e') (TT cc δ e e' he he' v) = v :=
      (TT cc δ e e' he he').left_inv v
    rwa [h2] at h1
  · exact laV_RR e e' M₁ M hM v
end GlobalTheory.TwU.KerMove
