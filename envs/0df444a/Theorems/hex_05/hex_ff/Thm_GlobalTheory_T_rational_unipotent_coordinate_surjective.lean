-- Prove2me | Theorems.hex_05.hex_ff.Thm_GlobalTheory_T_rational_unipotent_coordinate_surjective
-- name    : GlobalTheory.T.rational_unipotent_coordinate_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:14:40.759454+00:00
-- url     : https://prove2.me/theorems/05ffb3a1-355a-5df4-a8dc-815fc2442966
-- title:
--   T: rational unipotent coordinate surjective
-- statement:
--   The T construction uses the rational unipotent coordinate surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjectiveStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjectiveStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_unipotent_coordinate_surjective : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ α : Fin d₁ → E, ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ coA σ W.J H' γ = fun j => inclR (F := F) (AF F) (α j) := by sorry
