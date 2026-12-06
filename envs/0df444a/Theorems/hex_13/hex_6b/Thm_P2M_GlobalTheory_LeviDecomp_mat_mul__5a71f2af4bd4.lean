-- Prove2me | Theorems.hex_13.hex_6b.Thm_P2M_GlobalTheory_LeviDecomp_mat_mul__5a71f2af4bd4
-- name    : P2M_GlobalTheory_LeviDecomp_mat_mul__5a71f2af4bd4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:58.945414+00:00
-- url     : https://prove2.me/theorems/136b2707-3e27-550c-a8db-0dde2e82b841
-- title:
--   P2 M Global Theory Levi Decomp mat mul  5a71f2af4bd4: P2 M Global Theory Levi Decomp mat mul  5a71f2af4bd4
-- statement:
--   The P2 M Global Theory Levi Decomp mat mul  5a71f2af4bd4 construction uses the P2 M Global Theory Levi Decomp mat mul  5a71f2af4bd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLeviClosureMem.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLeviClosureMem.lean#L19-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_e9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMem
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
open GlobalTheory GlobalTheory.LeviDecomp
open Matrix GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_LeviDecomp_mat_mul__5a71f2af4bd4 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«LeviDecomp».«mat_mul'» := P2M_GlobalTheory_LeviDecomp_mat_mul__5a71f2af4bd4
