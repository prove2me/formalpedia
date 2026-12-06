-- Prove2me | Theorems.hex_19.hex_3d.Thm_P2M_GlobalTheory_UnipComm_det_ne_of_hasSig__a3b1a4eb7ca9
-- name    : P2M_GlobalTheory_UnipComm_det_ne_of_hasSig__a3b1a4eb7ca9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:33:07.151813+00:00
-- url     : https://prove2.me/theorems/193debbc-204a-5046-8b15-2cfe17aa577a
-- title:
--   P2 M Global Theory Unip Comm det ne of has Sig  a3b1a4eb7ca9: P2 M Global Theory Unip Comm det ne of has Sig  a3b1a4eb7ca9
-- statement:
--   The P2 M Global Theory Unip Comm det ne of has Sig  a3b1a4eb7ca9 construction uses the P2 M Global Theory Unip Comm det ne of has Sig  a3b1a4eb7ca9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L85-L96

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem P2M_GlobalTheory_UnipComm_det_ne_of_hasSig__a3b1a4eb7ca9 {n r s : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : HasSig M r s) : M.det ≠ 0 := by sorry

alias «GlobalTheory».«UnipComm».«det_ne_of_hasSig'» := P2M_GlobalTheory_UnipComm_det_ne_of_hasSig__a3b1a4eb7ca9
