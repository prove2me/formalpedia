-- Prove2me | Theorems.hex_01.hex_4f.Thm_GlobalTheory_DblThetaProd_tsum_prod_mul
-- name    : GlobalTheory.DblThetaProd.tsum_prod_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:05:12.400027+00:00
-- url     : https://prove2.me/theorems/014f6a0d-f03c-57a4-b0f7-b4ee7dcd9043
-- title:
--   Dbl Theta Prod: tsum prod mul
-- statement:
--   The Dbl Theta Prod construction uses the tsum prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformDoubledTargetBoxProduct.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformDoubledTargetBoxProduct.lean#L13-L36

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_f9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledTargetBoxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.DblThetaProd

theorem GlobalTheory.DblThetaProd.tsum_prod_mul {α β : Type} (f : α → ℂ) (g : β → ℂ) :
    ∑' p : α × β, f p.1 * g p.2 = (∑' a, f a) * (∑' b, g b) := by sorry
