-- Prove2me | Theorems.hex_2d.hex_80.Thm_P2M_GlobalTheory_StdPairZeta_blk__mul_558205fc2ba9
-- name    : P2M_GlobalTheory_StdPairZeta_blk__mul_558205fc2ba9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:08:00.399483+00:00
-- url     : https://prove2.me/theorems/2d806181-638c-5628-b7a2-5e9cd3620af6
-- title:
--   P2 M Global Theory Std Pair Zeta blk  mul 558205fc2ba9: P2 M Global Theory Std Pair Zeta blk  mul 558205fc2ba9
-- statement:
--   The P2 M Global Theory Std Pair Zeta blk  mul 558205fc2ba9 construction uses the P2 M Global Theory Std Pair Zeta blk  mul 558205fc2ba9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKOOfIsGLO.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKOOfIsGLO.lean#L25-L27

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_76.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKOOfIsGLO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] measFvZetaA
attribute [local instance] borelFvZetaA
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.StdPairZeta
open GlobalTheory.OneSquareZeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_StdPairZeta_blk__mul_558205fc2ba9 {m a a' : ℕ} (M : Matrix (Fin m) (Fin a) k) (X : Matrix (Fin a) (Fin (a + a')) k) :
    blk₁ (M * X) = M * blk₁ X := by sorry

alias «GlobalTheory».«StdPairZeta».«blk₁_mul» := P2M_GlobalTheory_StdPairZeta_blk__mul_558205fc2ba9
