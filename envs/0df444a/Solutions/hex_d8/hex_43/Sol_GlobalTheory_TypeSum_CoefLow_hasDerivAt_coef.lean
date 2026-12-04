-- Prove2me | solution 1 for GlobalTheory.TypeSum.CoefLow.hasDerivAt_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:05.368769+00:00
-- url     : https://prove2.me/submissions/906ac471-df75-4e38-9c0d-514cd2888454

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerApprox
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_cb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CasselmanWallachExtensionBanachTargetStatement
import Definitions.hex_9c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAveragedOperatorMappingToKFiniteStatement
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Theorems.hex_a2.hex_51.Thm_GlobalTheory_TypeSum_Sm_translate
import Theorems.hex_3b.hex_2c.Thm_GlobalTheory_TypeSum_SobFun_translate
import Theorems.hex_a7.hex_ec.Thm_GlobalTheory_TypeSum_Std_hasDerivAt_sobFun
import Theorems.hex_b5.hex_83.Thm_GlobalTheory_TypeSum_exp_add_smul
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_TypeSum_exp_mem_UJ
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_TypeSum_mul_mem_UJ
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_TypeSum_sigma_mul
import Theorems.hex_3a.hex_1b.Thm_GlobalTheory_TypeSum_sobFun_of_sobCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology ENNReal
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefLow
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx n → (H →L[ℂ] H)}
variable [CompleteSpace H]
namespace GlobalTheory.TypeSum.CoefLow
theorem _root_.solution (h : Std ε σ) {ℓ : H →ₗ[ℂ] ℂ} (hℓ : Sobolev₂ (lieSet ε) σ ℓ) {v : H} (hv : Sm ε σ v)
    {X : Mx n} (hX : X ∈ lieSet ε) {g : Mx n} (hg : g ∈ UJset ε) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ℓ (σ (g * NormedSpace.exp (t • X)) v))
      (ℓ (σ (g * NormedSpace.exp (s • X)) (dRep σ X v))) s := by
  have hs := mul_mem_UJ hg (exp_mem_UJ hX s)
  have h1 := h.hasDerivAt_sobFun ((sobFun_of_sobCont hℓ).translate h.1 hs) hv hX
  have h2 := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h1)
  refine HasDerivAt.congr_of_eventuallyEq h2 (Filter.Eventually.of_forall fun t => ?_)
  show _ = ℓ (σ _ (σ _ v))
  rw [← sigma_mul h.1 hs (exp_mem_UJ hX _), mul_assoc, ← exp_add_smul, add_sub_cancel]
end GlobalTheory.TypeSum.CoefLow
