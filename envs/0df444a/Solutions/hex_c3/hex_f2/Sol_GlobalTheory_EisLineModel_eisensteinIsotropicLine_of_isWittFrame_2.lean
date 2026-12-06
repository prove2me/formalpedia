-- Prove2me | solution 2 for GlobalTheory.EisLineModel.eisensteinIsotropicLine_of_isWittFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:45.267897+00:00
-- url     : https://prove2.me/submissions/e384d1c6-0e73-47bc-93d1-fd5c785d4586

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_7d.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsModerateFormAdd_0a888950bd7c33e7
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_62.hex_0c.Thm_GlobalTheory_EisLine_isModerateForm_proj
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisLine
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.EisLineModel
theorem _root_.solution (hP : GlobalTheory.Published.EisensteinIsotropicLine) (hc : IsCMExt F E σ) (hu : Algebra.Unramified (𝓞 F) (𝓞 E))
    (hJ : IsHermND σ J) {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} (hW : IsWittFrame σ J X Y)
    {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)} (hA : IsAdapted σ J X Y L a) {h : GAd σ J → ℝ}
    (h1 : ∀ g, ∃ p, ∃ l : (AF F ⊗[F] E)ˣ, (matHom _ σ J p).1 * adMat F (X.submatrix id fun _ : Fin 1 => 0) =
      l.1 • adMat F (X.submatrix id fun _ : Fin 1 => 0) ∧ ∃ k ∈ levelAll σ J L a, g = p * k)
    (h2 : ∀ p, ∀ l : (AF F ⊗[F] E)ˣ, (matHom _ σ J p).1 * adMat F (X.submatrix id fun _ : Fin 1 => 0) =
      l.1 • adMat F (X.submatrix id fun _ : Fin 1 => 0) → ∀ k ∈ levelAll σ J L a, h (p * k) = absE F E l) :
    ∃ (Eis : ℂ → GAd σ J → ℂ) (c : ℂ → ℂ), MeromorphicOn c Set.univ ∧ (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, c s ≠ 0) ∧
      ∀ g s₀, MeromorphicAt (fun s => Eis s g) s₀ := by
  obtain ⟨Eis, c, -, -, h3, h4, h5⟩ := hP F E σ hc hu n J hJ r X Y hW _ _ rfl rfl L a hA h h1 h2
  refine ⟨Eis, c, h3, fun s₀ => (h5 s₀).mono fun s hs => left_ne_zero_of_mul_eq_one hs.1, fun g s₀ => ?_⟩
  obtain ⟨k, U, H, hU, e, -, hd⟩ := h4 s₀
  have a1 : AnalyticAt ℂ (fun s => H s g) s₀ := (hd _ (isModerateForm_proj σ J g)).analyticAt hU
  have a2 : MeromorphicAt (fun s => H s g / (s - s₀) ^ k) s₀ :=
    a1.meromorphicAt.fun_div (by fun_prop)
  refine a2.congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with s hs hs'
  rw [e s hs hs' g, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 hs'))]
end GlobalTheory.EisLineModel
