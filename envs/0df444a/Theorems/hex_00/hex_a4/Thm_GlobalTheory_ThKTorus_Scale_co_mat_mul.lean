-- Prove2me | Theorems.hex_00.hex_a4.Thm_GlobalTheory_ThKTorus_Scale_co_mat_mul
-- name    : GlobalTheory.ThKTorus.Scale.co_mat_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:17:11.172224+00:00
-- url     : https://prove2.me/theorems/00a4ad1c-6ac8-5bc1-b5e6-4b281ea4a74e
-- title:
--   Scale: co mat mul
-- statement:
--   The Scale construction uses the co mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFrameBlockEigenRelation.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFrameBlockEigenRelation.lean#L78-L87

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlocksEvaluationStatement
import Definitions.hex_3a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlockEigenRelation
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.Scale
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKTorus.Scale.co_mat_mul {σ : E →ₐ[F] E} {n d q : ℕ} {J : Matrix (Fin n) (Fin n) E} {JW : Matrix (Fin d) (Fin d) E}
    {x y : Fin q → Fin n → E} {co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F JW)) (Fin n × Fin d)}
    {blk : Fin q → Finset (Fin n × Fin d)} (hco : IsFrameCo σ J JW x y co blk) {t : Fin q → ℝ} {a : UA σ J}
    (ht : ∀ i, 0 < t i) (hta : IsTorusU x y t a) (w : Matrix (Fin n) (Fin d) (AE F E)) :
    co.e (mat a * w) = (blkScale blk (fun i => (t i)⁻¹) (co.e w).1, blkScale blk t (co.e w).2) := by sorry
