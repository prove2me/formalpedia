-- Prove2me | solution 1 for GlobalTheory.UnipComm.sesq_mulVec_rect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:34:13.50329+00:00
-- url     : https://prove2.me/submissions/e4344b9a-bf99-4c8f-b158-174810e954ce

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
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
noncomputable section
open GlobalTheory GlobalTheory.UnipComm
open Matrix GlobalTheory.LeviTorusExists
variable {R : Type} [CommRing R] {d d₁ : ℕ} {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}
namespace GlobalTheory.UnipComm
theorem _root_.solution (ι : Matrix (Fin d) (Fin d₁) R) (z z' : Fin d₁ → R) :
    sesq c j (ι *ᵥ z) (ι *ᵥ z') = z ⬝ᵥ (ιᵀ * j * ι.map c) *ᵥ fun i => c (z' i) := by
  have : (fun i => c ((ι *ᵥ z') i)) = ι.map c *ᵥ fun i => c (z' i) := by
    ext i; exact RingHom.map_mulVec c ι z' i
  rw [sesq, this, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm (ι *ᵥ z), dotProduct_mulVec,
    dotProduct_comm]
end GlobalTheory.UnipComm
