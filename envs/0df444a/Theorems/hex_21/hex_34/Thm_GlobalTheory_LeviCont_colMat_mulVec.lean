-- Prove2me | Theorems.hex_21.hex_34.Thm_GlobalTheory_LeviCont_colMat_mulVec
-- name    : GlobalTheory.LeviCont.colMat_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:21:10.115385+00:00
-- url     : https://prove2.me/theorems/2134f0ce-92a5-5efd-ab3a-35c1de34cfac
-- title:
--   Levi Cont: col Mat mul Vec
-- statement:
--   The Levi Cont construction uses the col Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L22-L27

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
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
open GlobalTheory GlobalTheory.LeviCont

theorem GlobalTheory.LeviCont.colMat_mulVec {n₁ : ℕ} {A : Type} [CommRing A] (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) A) (x y : Fin (n₁ + 2) → A)
    (c : Fin (n₁ + 2) → A) :
    colMat ι x y *ᵥ c = ι *ᵥ (fun j => c (Fin.castSucc (Fin.castSucc j))) + c (Fin.castSucc (Fin.last n₁)) • x +
      c (Fin.last (n₁ + 1)) • y := by sorry
