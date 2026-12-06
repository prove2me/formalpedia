-- Prove2me | solution 1 for GlobalTheory.IdxTensor.cut_linindep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:44.380137+00:00
-- url     : https://prove2.me/submissions/dac2debb-cd10-4de7-ba08-fd7299d59384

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
import Theorems.hex_96.hex_03.Thm_GlobalTheory_T_linearIndependent_images_of_iSupIndep_rankOne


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
namespace GlobalTheory.IdxTensor
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] {p m n : ℕ} (ell : Submodule (𝓞 K) (Fin m → K))
    (M : Fin p → ((Fin m → K) →ₗ[K] (Fin n → K))) (v : Fin m → K), v ≠ 0 → ∀ (𝔟 : Submodule (𝓞 K) K),
    𝔟 ≠ ⊥ → (∀ e, e ∈ ell ↔ ∃ β ∈ 𝔟, e = β • v) → (∀ a, Function.Injective (M a)) →
    iSupIndep (fun a => Submodule.span K
      ((ell.map ((M a).restrictScalars (𝓞 K)) : Submodule (𝓞 K) (Fin n → K)) : Set (Fin n → K))) →
    LinearIndependent K (fun a => M a v) := GlobalTheory.T.linearIndependent_images_of_iSupIndep_rankOne
end GlobalTheory.IdxTensor
