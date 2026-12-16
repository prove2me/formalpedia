-- Prove2me | solution 1 for GlobalTheory.KeyTheta.exists_nzFib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:07.861138+00:00
-- url     : https://prove2.me/submissions/307b57a8-7af7-472f-b46f-4b6a012a277f

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnOfPowOne
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedThetaSectionNonzeroEveryFibre
import Theorems.hex_7e.hex_7a.Thm_GlobalTheory_KeyTheta_prodSec_mem
import Theorems.hex_20.hex_61.Thm_GlobalTheory_KeyTheta_prodSec_fib
import Theorems.hex_c8.hex_5c.Thm_GlobalTheory_KeyTheta_sec_of_secOn_top
import Theorems.hex_6a.hex_61.Thm_GlobalTheory_KeyTheta_prodSec_agree
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d5.hex_ec.Thm_GlobalTheory_ZH_exists_secOn_glue
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.KeyTheta
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ZH.ArithBase o Ω] (S : ZH.ThetaSys o Ω) (ρ : S.Real) (M : ZH.RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Zh : ZH.ZHOut ρ M U₀ EE), S.Over₀ M U₀ → ∀ (δ : LB M.Z) (t : S.Gam → δ.Sec), δ.IsLB → (⨆ a, nonzeroLocus (t a)) = ⊤ → ZM.SecCoord δ t M.pt S.th → (∀ a, ∀ z ∈ nonzeroLocus (t a), a ∈ S.supI M z) → ∃ σ : (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)).Sec, NzFib σ := by
  intro o Ω _ _ _ _ S ρ M U₀ EE Zh hO δ t hδ hcov hsc hsup
  choose σ hσ hg hne using fun a => Zh.theta (nonzeroLocus (t a)) a (hsup a)
  have hle : ∀ q : S.Gam × δ.ι, M.Z.basicOpen ((t q.1).f q.2) ≤ nonzeroLocus (t q.1) := fun q =>
    le_iSup (fun k => M.Z.basicOpen ((t q.1).f k)) q.2
  have hcovY : ∀ y : M.Z, ∃ q : S.Gam × δ.ι, y ∈ M.Z.basicOpen ((t q.1).f q.2) := by
    intro y
    have hy : y ∈ (⨆ a, nonzeroLocus (t a)) := hcov ▸ trivial
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 ha
    exact ⟨(a, k), hk⟩
  obtain ⟨τ, hτ, hres⟩ := ZH.exists_secOn_glue (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)) ⊤
    (fun q : S.Gam × δ.ι => Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t q.1).f q.2)) (fun _ => le_top)
    (fun x _ => hcovY (Zh.G.hom x))
    (fun q => GlobalTheory.KeyTheta.prodSec Zh.G.hom Zh.L.L δ (hle q) (σ q.1) (t q.1))
    (fun q => GlobalTheory.KeyTheta.prodSec_mem Zh.G.hom Zh.L.L δ (hle q) (σ q.1) (t q.1) (hσ q.1))
    (fun q q' p => GlobalTheory.KeyTheta.prodSec_agree o Ω S ρ M U₀ EE Zh hO.ne δ t hsc q.1 q'.1 _ _ (σ q.1) (σ q'.1) (hσ q.1) (hσ q'.1) (hg q.1) (hg q'.1)
      q.2 q'.2 (hle q) (hle q') p)
  obtain ⟨s, hs⟩ := GlobalTheory.KeyTheta.sec_of_secOn_top _ τ hτ
  refine ⟨s, fun y => ?_⟩
  obtain ⟨q, hq⟩ := hcovY y
  obtain ⟨z, p, hz, hzb⟩ := GlobalTheory.KeyTheta.prodSec_fib Zh.G.hom Zh.L.L δ (σ q.1) (t q.1) (hne q.1) q.2 (hle q) y hq
  refine ⟨z, hz, hs p z ?_⟩
  rw [← hres q p, Scheme.basicOpen_res] at hzb
  exact hzb.2
end GlobalTheory.KeyTheta
