-- Prove2me | Theorems.hex_3f.hex_47.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsProj_____4959eab8d53a
-- name    : P2M_GlobalTheory_ThK_FlagSemi_IsProj_____4959eab8d53a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:06.078178+00:00
-- url     : https://prove2.me/theorems/3f47edf2-e1b4-5a97-b6bd-a35de5e04061
-- title:
--   P2 M Global Theory Th K Flag Semi Is Proj     4959eab8d53a: P2 M Global Theory Th K Flag Semi Is Proj     4959eab8d53a
-- statement:
--   The P2 M Global Theory Th K Flag Semi Is Proj     4959eab8d53a construction uses the P2 M Global Theory Th K Flag Semi Is Proj     4959eab8d53a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L108-L109

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
open GlobalTheory.LeviUnitary
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagSemi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n m k : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin m) (Fin m) E} {J₂ : Matrix (Fin k) (Fin k) E}
  {ι : Matrix (Fin n) (Fin m) E} {π : Matrix (Fin m) (Fin n) E} {ι' : Matrix (Fin m) (Fin k) E} {π' : Matrix (Fin k) (Fin m) E}

theorem P2M_GlobalTheory_ThK_FlagSemi_IsProj_____4959eab8d53a (h : IsProj σ J J₁ ι π) (z : Fin m → AE F E) : incM F π *ᵥ (incM F ι *ᵥ z) = z := by sorry

alias «GlobalTheory».«ThK».«FlagSemi».«IsProj».«π_ι» := P2M_GlobalTheory_ThK_FlagSemi_IsProj_____4959eab8d53a
