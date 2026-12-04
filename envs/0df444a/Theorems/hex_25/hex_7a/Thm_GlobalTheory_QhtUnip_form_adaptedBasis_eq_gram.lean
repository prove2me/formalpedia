-- Prove2me | Theorems.hex_25.hex_7a.Thm_GlobalTheory_QhtUnip_form_adaptedBasis_eq_gram
-- name    : GlobalTheory.QhtUnip.form_adaptedBasis_eq_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:05:25.814644+00:00
-- url     : https://prove2.me/theorems/257aae5c-6aae-5722-b36b-53b4ca7d67be
-- title:
--   Qht Unip: form adapted Basis eq gram
-- statement:
--   The Qht Unip construction uses the form adapted Basis eq gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean#L27-L44

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEq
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
open GlobalTheory GlobalTheory.QhtUnip

theorem GlobalTheory.QhtUnip.form_adaptedBasis_eq_gram : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ i j : Ix m, form σ W.J (fun r => basP H r i) (fun r => basP H r j) = gI W₁.J i j := by sorry
