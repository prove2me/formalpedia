-- Prove2me | solution 1 for PI.LocMassTypW.SD.stdH_kS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:22.126381+00:00
-- url     : https://prove2.me/submissions/fa591748-6c94-46f5-8335-054e2bcdc263

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_e8.hex_11.Thm_PI_LocMassTypW_SD_fst_proj_split_matrix_mulVec
import Theorems.hex_59.hex_a1.Thm_PI_LocMassTypW_SD_snd_proj_split_matrix_mulVec
import Theorems.hex_3a.hex_2d.Thm_PI_LocMassTypW_SD_fst_proj_standard_hermitian_form
import Theorems.hex_0c.hex_ba.Thm_PI_LocMassTypW_SD_snd_proj_standard_hermitian_form
import Theorems.hex_ec.hex_6a.Thm_PI_LocMassTypW_dot_mulVec_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)
namespace PI.LocMassTypW
namespace SD
theorem _root_.solution {n : ℕ} (k₁ k₂ : Matrix (Fin n) (Fin n) (Fv F v)) (h21 : k₂ᵀ * k₁ = 1)
    (h12 : k₁ᵀ * k₂ = 1) (x y : Fin n → Fv F v ⊗[F] E) :
    stdH σ (D.kS k₁ k₂ *ᵥ x) (D.kS k₁ k₂ *ᵥ y) = stdH σ x y := by
  apply D.ext
  · rw [SD.fst_proj_standard_hermitian_form, SD.fst_proj_standard_hermitian_form]
    have e1 : (fun i => D.π₂ ((D.kS k₁ k₂ *ᵥ x) i)) = k₂ *ᵥ (fun j => D.π₂ (x j)) := by
      funext i; exact D.snd_proj_split_matrix_mulVec k₁ k₂ x i
    have e2 : (fun i => D.π₁ ((D.kS k₁ k₂ *ᵥ y) i)) = k₁ *ᵥ (fun j => D.π₁ (y j)) := by
      funext i; exact D.fst_proj_split_matrix_mulVec k₁ k₂ y i
    rw [e1, e2, dot_mulVec_mulVec, h21, one_mulVec]
  · rw [SD.snd_proj_standard_hermitian_form, SD.snd_proj_standard_hermitian_form]
    have e1 : (fun i => D.π₁ ((D.kS k₁ k₂ *ᵥ x) i)) = k₁ *ᵥ (fun j => D.π₁ (x j)) := by
      funext i; exact D.fst_proj_split_matrix_mulVec k₁ k₂ x i
    have e2 : (fun i => D.π₂ ((D.kS k₁ k₂ *ᵥ y) i)) = k₂ *ᵥ (fun j => D.π₂ (y j)) := by
      funext i; exact D.snd_proj_split_matrix_mulVec k₁ k₂ y i
    rw [e1, e2, dot_mulVec_mulVec, h12, one_mulVec]
end SD
end PI.LocMassTypW
