-- Prove2me | Theorems.hex_29.hex_36.Thm_GlobalTheory_T_isotropicEisensteinSeries_rationalPoints_permute_terms
-- name    : GlobalTheory.T.isotropicEisensteinSeries_rationalPoints_permute_terms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:02:40.597227+00:00
-- url     : https://prove2.me/theorems/2936c1a2-aa77-5f2c-b630-b147deee0a1e
-- title:
--   T: isotropic Eisenstein Series rational Points permute terms
-- statement:
--   The T construction uses the isotropic Eisenstein Series rational Points permute terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicEisensteinSeriesRationalPointsPermuteTeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicEisensteinSeriesRationalPointsPermuteTeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTe
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotropicEisensteinSeries_rationalPoints_permute_terms : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → ∀ T, IsRepsJ σ J X T → (∀ γ ∈ ratPts σ J, ∃ π : T ≃ T, ∀ (i : T) g, h (i.1.1 * (γ * g)) = h ((π i).1.1 * g)) ∧ (∃ i : T, ∀ g, h (i.1.1 * g) = h g) ∧ (∀ γ ∈ (ratPts σ J ⊓ GlobalTheory.StdPar.frameStab σ J X ⊤), ∀ g, h (γ * g) = h g) ∧ ∀ γ : ratPts σ J, ∃! t, t ∈ T ∧ ((γ * t⁻¹ : ratPts σ J) : GAd σ J) ∈ (ratPts σ J ⊓ GlobalTheory.StdPar.frameStab σ J X ⊤) := by sorry
