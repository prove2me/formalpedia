-- Prove2me | solution 2 for GlobalTheory.TwU.KerMove.kernel_theta_move_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:19.540153+00:00
-- url     : https://prove2.me/submissions/d2a5e170-f3d9-4a84-a87f-01f57a2872f3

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
import Theorems.hex_da.hex_2b.Thm_GlobalTheory_TwU_KerMove_repsOf_of_exists
import Theorems.hex_18.hex_6b.Thm_GlobalTheory_TwU_KerMove_xiL_transport
import Theorems.hex_af.hex_dd.Thm_GlobalTheory_TwU_KerMove_exists_reps_symm
import Theorems.hex_e7.hex_59.Thm_GlobalTheory_TwU_KerMove_hK_TT
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_TwU_KerMove_alK_TT
import Theorems.hex_ef.hex_fb.Thm_GlobalTheory_TwU_KerMove_twO_map
import Theorems.hex_22.hex_c5.Thm_GlobalTheory_TwU_KerMove_perO_map
import Theorems.hex_f7.hex_1b.Thm_GlobalTheory_TwU_KerMove_homO_RR
import Theorems.hex_a9.hex_17.Thm_GlobalTheory_TwU_KerMove_homO_RR_inv
import Theorems.hex_fb.hex_b5.Thm_GlobalTheory_TwU_KerMove_TT_mem_iff
import Theorems.hex_bf.hex_be.Thm_GlobalTheory_TwU_KerMove_tau_nonempty
import Theorems.hex_8d.hex_51.Thm_GlobalTheory_TwU_KerMove_onV_TT
import Theorems.hex_e3.hex_a9.Thm_GlobalTheory_TwU_KerMove_split_of_adm
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_TwU_KerMove_finIdx_of_adm
import Theorems.hex_89.hex_0c.Thm_GlobalTheory_TwU_KerMove_eNat_fixed
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_b3.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_tau_nonempty
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_36.hex_0b.Thm_Formalism_L2_Ker_embH_inj
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d3.hex_9a.Thm_GlobalTheory_TwU_DatLoc_invOn
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d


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
variable (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ)
  (N : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E a)) (N' : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E b))
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hVec : B.VecP χ) (hEq : B.EqP χ) (hcl : 0 < cl) (hSS : ∀ Q ∈ SS, Formalism.L2.Col.conjPrime₂ Q ∉ SS)
    (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ) (hA : TaylorLogMetric.admitted D a b N N') (hDat : GlobalTheory.TwU.DatLoc D cc SS cl N N' Ξ)
    (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E) (he : e * star e = 1) (he' : e' * star e' = 1) :
    kerTh B χ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') (fun x => Ξ (Matrix.toLin' (star e') ∘ₗ x ∘ₗ Matrix.toLin' e)) =
      TaylorLogMetric.pull D B.tor e e' (kerTh B χ SS cl N N' Ξ) := by
  classical
  have := tau_nonempty D
  have p1 : ∀ x ∈ perO (aaOf D cc) (SDLat.smulLat e N) (SDLat.smulLat e' N'), RR e e' x ∈ perO (aaOf D cc) N N' :=
    perO_map _ _ _ _ _ (RR e e') (homO_RR e e' he' N N')
  have p2 : ∀ x ∈ perO (aaOf D cc) N N', RR (star e) (star e') x ∈ perO (aaOf D cc) (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    perO_map _ _ _ _ _ (RR (star e) (star e')) (homO_RR_inv e e' he N N')
  have hΛ : ∀ v, TT cc δ e e' he he' v ∈ lamK cc δ N N' ↔ v ∈ lamK cc δ (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    TT_mem_iff e e' he he' _ _ p1 p2
  have hAh : ∀ v, TT cc δ e e' he he' v ∈ halfA cc δ SS cl N N' ↔ v ∈ halfA cc δ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    TT_mem_iff e e' he he' _ _ (twO_map (RR e e') _ _ p1 cl _) (twO_map (RR (star e) (star e')) _ _ p2 cl _)
  have hBh : ∀ v, TT cc δ e e' he he' v ∈ halfB cc δ SS cl N N' ↔ v ∈ halfB cc δ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') :=
    TT_mem_iff e e' he he' _ _ (twO_map (RR e e') _ _ p1 cl _) (twO_map (RR (star e) (star e')) _ _ p2 cl _)
  have hΛA : ∀ v, TT cc δ e e' he he' v ∈ lamK cc δ N N' ⊓ halfA cc δ SS cl N N' ↔
      v ∈ lamK cc δ (SDLat.smulLat e N) (SDLat.smulLat e' N') ⊓ halfA cc δ SS cl (SDLat.smulLat e N) (SDLat.smulLat e' N') := fun v => by
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, hΛ, hAh]
  have hyp := split_of_adm SS cl N N' B hcc hδ hδ0 hA hcl hSS
  have hI := finIdx_of_adm (cc := cc) (δ := δ) SS cl N N' hA hcl
  have hθ := eNat_fixed N N' B χ hcc hδ hVec hA
  have hΦ : InvOn (halfA cc δ SS cl N N') (halfB cc δ SS cl N N') (onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ Ξ) :=
    hDat.invOn (fun τ => TaylorLogMetric.embT D τ) δ (embH_inj _ hδ0)
  have hvec : B.eNat χ a b (SDLat.smulLat e N) (SDLat.smulLat e' N') = fun v => B.eNat χ a b N N' (TT cc δ e e' he he' v) :=
    (hEq.1 a b ⟨N, hA.2.2.1⟩ ⟨N', hA.2.2.2⟩ hA.1 hA.2.1 ⟨e, Matrix.mem_unitaryGroup_iff.2 he⟩
      ⟨e', Matrix.mem_unitaryGroup_iff.2 he'⟩).symm
  have hdat : onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (fun x => Ξ (Matrix.toLin' (star e') ∘ₗ x ∘ₗ Matrix.toLin' e)) =
      fun v => onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ Ξ (TT cc δ e e' he he' v) :=
    funext (onV_TT hδ0 e e' he he' Ξ)
  funext z
  unfold kerTh thC xiV
  rw [hdat, hvec]
  exact xiL_transport (hK D cc δ a b) (alK D cc δ a b) (TT cc δ e e' he he') hyp (hK_TT e e' he he') (alK_TT e e' he he') hΛ hAh hBh
    (repsOf_spec _ _ hI.1) (repsOf_spec _ _ hI.2.1) (repsOf_spec _ _ hI.2.2)
    (repsOf_of_exists (exists_reps_symm _ (repsOf_spec _ _ hI.1) hΛ hAh))
    (repsOf_of_exists (exists_reps_symm _ (repsOf_spec _ _ hI.2.1) hBh hΛA))
    (repsOf_of_exists (exists_reps_symm _ (repsOf_spec _ _ hI.2.2) hΛ hBh)) 1 hθ hΦ z
end GlobalTheory.TwU.KerMove
