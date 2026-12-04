-- Prove2me | solution 1 for P2M_GlobalTheory_TwU_LawAll_comm2__9cc02a91bc51
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:09:39.39988+00:00
-- url     : https://prove2.me/submissions/d872e84f-f682-412c-b1aa-5e2faaa5eb2a

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_bc.hex_d9.Thm_P2M_GlobalTheory_TwU_LawAll_linSub_linSub__ff5d5758fc4b
import Theorems.hex_ff.hex_b4.Thm_GlobalTheory_TwU_LawAll_linSub_lkB
import Theorems.hex_3b.hex_96.Thm_GlobalTheory_TwU_LawAll_vMat_comm
import Theorems.hex_da.hex_d4.Thm_GlobalTheory_TwU_LawAll_lkB_eGL
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution (hLP : LamPos X E pos lam ρ) (j : ℕ) (La' : X.Lt (j + 1))
    (e : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E) (he : e * star e = 1) (g : MvPowerSeries (X.ZA j) ℂ_[p]) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    SA X ℂ_[p] j (eGL' X ρ e he) (linSub (vMat ℂ_[p] fd cS j La') g) =
      linSub (vMat ℂ_[p] fd cS j La') (linSub (fun x y => rMat cc δ lam e (kapOf X pos j x) (kapOf X pos j y)) g) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  rw [← linSub_lkB, linSub_linSub', linSub_linSub']
  congr 1
  funext x y
  rw [vMat_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [lkB_eGL X E pos cc δ lam ρ hLP j e he x z]
end GlobalTheory.TwU.LawAll
