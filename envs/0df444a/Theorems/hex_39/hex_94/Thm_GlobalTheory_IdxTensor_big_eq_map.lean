-- Prove2me | Theorems.hex_39.hex_94.Thm_GlobalTheory_IdxTensor_big_eq_map
-- name    : GlobalTheory.IdxTensor.big_eq_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:54:40.308563+00:00
-- url     : https://prove2.me/theorems/3994aa95-e277-50c6-bed4-e4826950fa8e
-- title:
--   Idx Tensor: big eq map
-- statement:
--   The Idx Tensor construction uses the big eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealRankOneTensorImageEqMap.lean#L109-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealRankOneTensorImageEqMap.lean#L109-L130

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantIndexIdealMapInjectiveEqColonStatement
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantSpanSpanEqGeneratorDetsStatement
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneFgLatticeEqFractionalIdealSmulVectorStatement
import Definitions.hex_1d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentImagesOfRankOneLatticeStatement
import Definitions.hex_51.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonPowMulCancelFgFractionalStatement
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonOneSpanImageEqMapStatement
import Definitions.hex_a1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanScaledMappedRowDetsEqPowMulSpanStatement
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexIdealRankOneTensorImageEqMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.IdxTensor

theorem GlobalTheory.IdxTensor.big_eq_map {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] (τE : E →+* K) {p m n : ℕ}
    (ell : Submodule (𝓞 K) (Fin m → K)) (M : Fin p → ((Fin m → K) →ₗ[K] (Fin n → K)))
    (Λ : Submodule (𝓞 E) (Fin p → E)) (v : Fin m → K) (𝔟 : Submodule (𝓞 K) K)
    (hell : ∀ e, e ∈ ell ↔ ∃ β ∈ 𝔟, e = β • v) :
    Submodule.span (𝓞 K) {w | ∃ c ∈ Λ, ∃ e ∈ ell, w = ∑ a, τE (c a) • M a e} =
      (Submodule.span (𝓞 K) {x | ∃ β ∈ 𝔟, ∃ c ∈ Λ, x = β • fun a => τE (c a)}).map
        ((Fintype.linearCombination K (fun a => M a v)).restrictScalars (𝓞 K)) := by sorry
