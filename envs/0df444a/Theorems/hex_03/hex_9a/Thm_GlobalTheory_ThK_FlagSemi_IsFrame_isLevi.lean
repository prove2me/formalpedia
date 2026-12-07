-- Prove2me | Theorems.hex_03.hex_9a.Thm_GlobalTheory_ThK_FlagSemi_IsFrame_isLevi
-- name    : GlobalTheory.ThK.FlagSemi.IsFrame.isLevi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:11.406342+00:00
-- url     : https://prove2.me/theorems/039a3c10-2e2f-5eec-a13b-238f5b19596a
-- title:
--   Is Frame: is Levi
-- statement:
--   The Is Frame construction uses the is Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L263-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L263-L266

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
variable {n m : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin m) (Fin m) E} {H : Plane E n m}
  {π : Matrix (Fin m) (Fin n) E}

theorem GlobalTheory.ThK.FlagSemi.IsFrame.isLevi {Y : Spc F E n} {Y₁ : Spc F E m} (h : IsFrame σ Y.J Y₁.J H π) (g : UA σ Y₁.J) :
    IsLevi (W₁ := Y₁) H 1 g (h.1.levi g) := by sorry
