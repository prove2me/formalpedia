-- Prove2me | Theorems.hex_33.hex_3a.Thm_GlobalTheory_UnipComm_det_ne_of_skew
-- name    : GlobalTheory.UnipComm.det_ne_of_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:26.546047+00:00
-- url     : https://prove2.me/theorems/333ae65a-884a-59d1-bcde-786731073b13
-- title:
--   Unip Comm: det ne of skew
-- statement:
--   The Unip Comm construction uses the det ne of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L98-L105

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipComm.det_ne_of_skew (B : Base F E) {n r s : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (h : ∀ w, HasSig (Complex.I • J.map (B.emb w).1) r s) : J.det ≠ 0 := by sorry
