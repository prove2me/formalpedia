-- Prove2me | Theorems.hex_16.hex_bb.Thm_P2M_GlobalTheory_IterBochner_mat_mul_inv__3aa1d571ba8b
-- name    : P2M_GlobalTheory_IterBochner_mat_mul_inv__3aa1d571ba8b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:59:04.794452+00:00
-- url     : https://prove2.me/theorems/16bb5568-cfd5-56fc-b19b-d060274c0468
-- title:
--   P2 M Global Theory Iter Bochner mat mul inv  3aa1d571ba8b: P2 M Global Theory Iter Bochner mat mul inv  3aa1d571ba8b
-- statement:
--   The P2 M Global Theory Iter Bochner mat mul inv  3aa1d571ba8b construction uses the P2 M Global Theory Iter Bochner mat mul inv  3aa1d571ba8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L160-L162

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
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
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_IterBochner_mat_mul_inv__3aa1d571ba8b {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) : mat a * mat a⁻¹ = 1 := by sorry

alias «GlobalTheory».«IterBochner».«mat_mul_inv'» := P2M_GlobalTheory_IterBochner_mat_mul_inv__3aa1d571ba8b
