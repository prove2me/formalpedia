-- Prove2me | Theorems.hex_27.hex_97.Thm_GlobalTheory_TwistDet_isUnit_det_of_eigen
-- name    : GlobalTheory.TwistDet.isUnit_det_of_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:09:39.216749+00:00
-- url     : https://prove2.me/theorems/2797a829-1cdf-55c0-ba54-9f985fde04c7
-- title:
--   Twist Det: is Unit det of eigen
-- statement:
--   The Twist Det construction uses the is Unit det of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSpanMatrixEqValDet.lean#L319-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSpanMatrixEqValDet.lean#L319-L419

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
open IsLocalRing

theorem GlobalTheory.TwistDet.isUnit_det_of_eigen {O : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] {W : Type}
    [AddCommGroup W] [Module O W] {n : ℕ} {bs : Fin n → W} (hbs : LinearIndependent O bs) {κ : Type}
    (good : ℕ → κ → Prop) (T : ℕ → κ → Module.End O W) (t : ℕ → κ → Matrix (Fin n) (Fin n) O)
    (hT : ∀ k p k' p', good k p → good k' p' → T k p * T k' p' = T k' p' * T k p)
    (ht : ∀ k p, good k p → ∀ a, T k p (bs a) = ∑ c, t k p c a • bs c) (s : Finset ℕ) (p₀ : κ) (c : ℕ → O)
    (hs : ∀ k ∈ s, good k p₀)
    (h : ∀ x ∈ Submodule.span O (Set.range bs), x ∉ maximalIdeal O • Submodule.span O (Set.range bs) →
      ∀ ev : ℕ → κ → O, (∀ k p, good k p → T k p x - ev k p • x ∈ maximalIdeal O • Submodule.span O (Set.range bs)) →
      IsUnit (1 + ∑ k ∈ s, c k * ev k p₀)) :
    IsUnit (1 + ∑ k ∈ s, c k • t k p₀).det := by sorry
