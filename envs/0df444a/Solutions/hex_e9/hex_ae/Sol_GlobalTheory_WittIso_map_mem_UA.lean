-- Prove2me | solution 1 for GlobalTheory.WittIso.map_mem_UA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:07.163194+00:00
-- url     : https://prove2.me/submissions/109cf967-7d38-40a7-b66d-8ecc2310ac7b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslation
import Theorems.hex_7c.hex_50.Thm_GlobalTheory_WittIso_inclR_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
open GlobalTheory GlobalTheory.WittIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.WittIso
theorem _root_.solution {g : Matrix (Fin n) (Fin n) E} (hg : gᵀ * J * g.map σ = J) (hd : g.det ≠ 0) :
    Matrix.GeneralLinearGroup.map (inclR (F := F) (AF F)) (Matrix.GeneralLinearGroup.mkOfDetNeZero g hd) ∈
      UG (cA σ) (incM F J) := by
  have hc : (fun e => cA σ e) ∘ (inclR (F := F) (AF F)) = (inclR (F := F) (AF F)) ∘ σ := by
    funext e; exact inclR_conj e
  show ((g.map (inclR (F := F) (AF F))))ᵀ * incM F J * (g.map (inclR (F := F) (AF F))).map (cA σ) = incM F J
  rw [Matrix.map_map, hc, ← Matrix.map_map, incM, ← Matrix.transpose_map]
  rw [← Matrix.map_mul (f := inclR (F := F) (AF F)), ← Matrix.map_mul (f := inclR (F := F) (AF F)), hg]
end GlobalTheory.WittIso
