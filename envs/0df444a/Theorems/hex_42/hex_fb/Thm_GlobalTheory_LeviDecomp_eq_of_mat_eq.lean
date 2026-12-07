-- Prove2me | Theorems.hex_42.hex_fb.Thm_GlobalTheory_LeviDecomp_eq_of_mat_eq
-- name    : GlobalTheory.LeviDecomp.eq_of_mat_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:11:31.039986+00:00
-- url     : https://prove2.me/theorems/42fbb146-890e-5340-a75e-66dbab0608dd
-- title:
--   Levi Decomp: eq of mat eq
-- statement:
--   The Levi Decomp construction uses the eq of mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLeviClosureMem.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLeviClosureMem.lean#L31-L32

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

theorem GlobalTheory.LeviDecomp.eq_of_mat_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g h : UA σ J} (e : mat g = mat h) : g = h := by sorry
