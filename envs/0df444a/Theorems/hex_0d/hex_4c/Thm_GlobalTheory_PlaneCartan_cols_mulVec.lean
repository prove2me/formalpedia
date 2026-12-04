-- Prove2me | Theorems.hex_0d.hex_4c.Thm_GlobalTheory_PlaneCartan_cols_mulVec
-- name    : GlobalTheory.PlaneCartan.cols_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:53.843394+00:00
-- url     : https://prove2.me/theorems/0d4ced8c-3a30-5411-83f0-d9d3cf7d7c3b
-- title:
--   Plane Cartan: cols mul Vec
-- statement:
--   The Plane Cartan construction uses the cols mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L138-L142

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_1d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
open GlobalTheory GlobalTheory.PlaneCartan
open Matrix

theorem GlobalTheory.PlaneCartan.cols_mulVec {n₁ : ℕ} (X Y : Fin (n₁ + 2) → ℂ) (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) ℂ) (w : Fin n₁ ⊕ Fin 2 → ℂ) :
    cols X Y ι *ᵥ w = ι *ᵥ (w ∘ Sum.inl) + w (Sum.inr 0) • X + w (Sum.inr 1) • Y := by sorry
