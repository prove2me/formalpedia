-- Prove2me | solution 1 for GlobalTheory.ThK.TorusCentre.vecMul_J_map_eq_zero_of_isAdapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:57:00.260431+00:00
-- url     : https://prove2.me/submissions/f9dbd85c-3fea-4a3d-b0c6-53667b168c2d

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_e8.hex_43.Thm_GlobalTheory_ThK_TorusCentre_form_swap
import Theorems.hex_30.hex_fc.Thm_GlobalTheory_ThK_TorusCentre_form_single
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_SiegelNormalForm_form_single
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap
import Theorems.hex_c2.hex_5c.Thm_PI_KEX_form_single
import Theorems.hex_93.hex_bd.Thm_PI_KoszulExact_form_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ : ℕ}
namespace GlobalTheory.ThK.TorusCentre
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hW : ∀ i j, σ (W.J j i) = -W.J i j) (hH : H.IsAdapted σ B W W₁ i₀ i₁) :
    H.x ᵥ* (W.J * H.ι.map σ) = 0 := by
  ext l
  rw [← form_single, form_swap hσ hW, (hH.orth _).1, map_zero, neg_zero, Pi.zero_apply]
end GlobalTheory.ThK.TorusCentre
