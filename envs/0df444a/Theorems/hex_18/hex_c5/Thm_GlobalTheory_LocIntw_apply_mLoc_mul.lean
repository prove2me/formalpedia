-- Prove2me | Theorems.hex_18.hex_c5.Thm_GlobalTheory_LocIntw_apply_mLoc_mul
-- name    : GlobalTheory.LocIntw.apply_mLoc_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:43:26.585734+00:00
-- url     : https://prove2.me/theorems/18c53746-1165-5010-8a17-522f082fc942
-- title:
--   Loc Intw: apply m Loc mul
-- statement:
--   The Loc Intw construction uses the apply m Loc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L462-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L462-L466

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0) (K : Subgroup (HA R σ Q))
variable {R σ Q ν K}
variable [TopologicalSpace R]

theorem GlobalTheory.LocIntw.apply_mLoc_mul (hσ : ∀ x, σ (σ x) = x) (hQ : Q = StdUnn.blk4 0 1 (-1) 0) {μ : (R ⊗[F] E)ˣ →* Circle} {s : ℂ}
    {Φ : HA R σ Q → ℂ} (hΦ : Φ ∈ psUp R σ Q ν K μ s) (a : GL (Fin n) (R ⊗[F] E)) (g : HA R σ Q) :
    Φ (mLoc R σ hσ hQ a * g) = μ (Matrix.GeneralLinearGroup.det a) *
      npow (ν (Matrix.GeneralLinearGroup.det a)) (s + (n : ℂ) / 2) * Φ g := by sorry
