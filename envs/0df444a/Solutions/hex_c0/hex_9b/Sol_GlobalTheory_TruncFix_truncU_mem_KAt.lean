-- Prove2me | solution 1 for GlobalTheory.TruncFix.truncU_mem_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:09:15.236488+00:00
-- url     : https://prove2.me/submissions/b11e4fb9-529f-4a48-af7d-87550cf604f2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_ad.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesInvariantStatement
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesSphericalStatement
import Definitions.hex_bc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedIdempotentTendstoStatement
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
import Definitions.hex_8f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerInertSphereStatement
import Definitions.hex_66.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStable
import Theorems.hex_52.hex_4f.Thm_GlobalTheory_TruncFix_truncMat_mulVec
import Theorems.hex_bc.hex_4c.Thm_GlobalTheory_TruncFix_mat_truncU
import Theorems.hex_ed.hex_6f.Thm_GlobalTheory_TruncFix_mat_truncU_inv
import Theorems.hex_e7.hex_15.Thm_GlobalTheory_TruncFix_truncU_mem_UAt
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
noncomputable section
open GlobalTheory GlobalTheory.TruncFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.TruncFix
theorem _root_.solution {d : ℕ} (W : Spc F E d) (v : Pl F) (k : UA σ W.J)
    (h : ∀ z ∈ GlobalTheory.InertSph.latAt W v, mat k *ᵥ z ∈ GlobalTheory.InertSph.latAt W v ∧ mat k⁻¹ *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) :
    truncU {v} k ∈ GlobalTheory.InertSph.KAt σ W v := by
  refine ⟨truncU_mem_UAt v k, fun z hz => ⟨?_, ?_⟩⟩
  · rw [mat_truncU, truncMat_mulVec W v _ hz (h z hz).1]; exact (h z hz).1
  · rw [mat_truncU_inv, truncMat_mulVec W v _ hz (h z hz).2]; exact (h z hz).2
end GlobalTheory.TruncFix
