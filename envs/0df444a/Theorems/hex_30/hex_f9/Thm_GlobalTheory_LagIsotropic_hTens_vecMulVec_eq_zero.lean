-- Prove2me | Theorems.hex_30.hex_f9.Thm_GlobalTheory_LagIsotropic_hTens_vecMulVec_eq_zero
-- name    : GlobalTheory.LagIsotropic.hTens_vecMulVec_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:39:54.787877+00:00
-- url     : https://prove2.me/theorems/30f97b60-8cba-5122-9dee-6d46fde16471
-- title:
--   Lag Isotropic: h Tens vec Mul Vec eq zero
-- statement:
--   The Lag Isotropic construction uses the h Tens vec Mul Vec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SympVecMulVecXEqZero.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SympVecMulVecXEqZero.lean#L12-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SympVecMulVecXEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.LagIsotropic

theorem GlobalTheory.LagIsotropic.hTens_vecMulVec_eq_zero {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
    {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A) (a b : α → A) (x : β → A)
    (hx : ∑ j, ∑ l, x j * JB j l * c (x l) = 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, Matrix.vecMulVec a x i j * JA i k * JB j l * c (Matrix.vecMulVec b x k l) = 0 := by sorry
