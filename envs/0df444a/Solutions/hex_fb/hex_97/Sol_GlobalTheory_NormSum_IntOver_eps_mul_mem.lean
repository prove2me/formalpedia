-- Prove2me | solution 1 for GlobalTheory.NormSum.IntOver.eps_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:41.470405+00:00
-- url     : https://prove2.me/submissions/74aa8e1d-36de-4ab4-a34d-bc6b24272525

import Mathlib
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeIsIntegralOverStandardLatticeStabilis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_NormSum_RepAt_val_nat
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.IntOver
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
namespace GlobalTheory.NormSum.IntOver
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : (m : 𝓞 F) ∉ v.asIdeal) (x : 𝒜)
    (hx : (m : 𝒜) * x ∈ 𝒮) : afsplitEps E v * x ∈ 𝒮 := by
  have hval : Valued.v (m : v.adicCompletion F) = 1 := by
    rw [RepAt.val_nat]
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun h' => hm ((v.valuation_lt_one_iff_mem _).1 h'))
  have hm0 : (m : v.adicCompletion F) ≠ 0 := fun h => by rw [h, map_zero] at hval; exact zero_ne_one hval
  have ha : (m : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hval, inv_one]
  set u : 𝒮 := RepAt.incInt ⟨afsplitI v (m : v.adicCompletion F)⁻¹, afsplitI_mem_intAd v _ ha⟩ with hu
  have e1 : afsplitI v (m : v.adicCompletion F)⁻¹ * (m : 𝔸) = afsplitI v 1 := by
    rw [← map_natCast (algebraMap F 𝔸) m]
    ext w
    rw [afsplit_mul_apply]
    congr 1
    change afsplitI v (m : v.adicCompletion F)⁻¹ w * algebraMap F (w.adicCompletion F) (m : F) = afsplitI v 1 w
    by_cases h : w = v
    · subst h
      rw [afsplitI_self, afsplitI_self, map_natCast]
      exact inv_mul_cancel₀ hm0
    · rw [afsplitI_ne v w h, afsplitI_ne v w h, zero_mul]
  have e2 : (u : 𝒜) * (m : 𝒜) = afsplitEps E v := by
    rw [hu]
    change (Algebra.TensorProduct.includeRight : 𝔸 →ₐ[F] 𝒜) (afsplitI v (m : v.adicCompletion F)⁻¹) * (m : 𝒜) = _
    rw [← map_natCast (Algebra.TensorProduct.includeRight : 𝔸 →ₐ[F] 𝒜) m, ← map_mul, e1, afsplitEps,
      Algebra.TensorProduct.one_def, afsplitIE_tmul]
    rfl
  rw [← e2, mul_assoc]
  exact mul_mem u.2 hx
end GlobalTheory.NormSum.IntOver
