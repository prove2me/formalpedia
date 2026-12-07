-- Prove2me | Theorems.hex_15.hex_b5.Thm_P2M_GlobalTheory_UnipCT_mat_mul_inv__8cd78f72affe
-- name    : P2M_GlobalTheory_UnipCT_mat_mul_inv__8cd78f72affe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:48.519511+00:00
-- url     : https://prove2.me/theorems/15b5b408-b0c2-5652-aee0-016abca69fbc
-- title:
--   P2 M Global Theory Unip CT mat mul inv  8cd78f72affe: P2 M Global Theory Unip CT mat mul inv  8cd78f72affe
-- statement:
--   The P2 M Global Theory Unip CT mat mul inv  8cd78f72affe construction uses the P2 M Global Theory Unip CT mat mul inv  8cd78f72affe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingIntegral.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingIntegral.lean#L15-L16

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_4c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingIntegral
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_UnipCT_mat_mul_inv__8cd78f72affe {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : mat g * mat g⁻¹ = 1 := by sorry

alias «GlobalTheory».«UnipCT».«mat_mul_inv'» := P2M_GlobalTheory_UnipCT_mat_mul_inv__8cd78f72affe
