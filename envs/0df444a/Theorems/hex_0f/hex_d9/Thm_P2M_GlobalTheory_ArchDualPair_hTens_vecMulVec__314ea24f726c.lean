-- Prove2me | Theorems.hex_0f.hex_d9.Thm_P2M_GlobalTheory_ArchDualPair_hTens_vecMulVec__314ea24f726c
-- name    : P2M_GlobalTheory_ArchDualPair_hTens_vecMulVec__314ea24f726c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:59:03.668277+00:00
-- url     : https://prove2.me/theorems/0fd9dd47-3801-5d04-a1c8-9f5049f53f47
-- title:
--   P2 M Global Theory Arch Dual Pair h Tens vec Mul Vec  314ea24f726c: P2 M Global Theory Arch Dual Pair h Tens vec Mul Vec  314ea24f726c
-- statement:
--   The P2 M Global Theory Arch Dual Pair h Tens vec Mul Vec  314ea24f726c construction uses the P2 M Global Theory Arch Dual Pair h Tens vec Mul Vec  314ea24f726c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticTraceBasisExists.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticTraceBasisExists.lean#L21-L32

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchDualPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ArchDualPair_hTens_vecMulVec__314ea24f726c (σ : E →ₐ[F] E) {n d : ℕ} (JA : Matrix (Fin n) (Fin n) E) (JB : Matrix (Fin d) (Fin d) E)
    (x x' : Fin n → E) (y y' : Fin d → E) :
    hTens σ JA JB (Matrix.vecMulVec x y) (Matrix.vecMulVec x' y') = form σ JA x x' * form σ JB y y' := by sorry

alias «GlobalTheory».«ArchDualPair».«hTens_vecMulVec'» := P2M_GlobalTheory_ArchDualPair_hTens_vecMulVec__314ea24f726c
