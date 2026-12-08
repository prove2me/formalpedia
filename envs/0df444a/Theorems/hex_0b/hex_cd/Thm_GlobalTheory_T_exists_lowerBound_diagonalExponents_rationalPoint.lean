-- Prove2me | Theorems.hex_0b.hex_cd.Thm_GlobalTheory_T_exists_lowerBound_diagonalExponents_rationalPoint
-- name    : GlobalTheory.T.exists_lowerBound_diagonalExponents_rationalPoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T07:06:30.273741+00:00
-- url     : https://prove2.me/theorems/0bcdf810-6cdc-59ec-8091-18a11b768222
-- title:
--   T: exists lower Bound diagonal Exponents rational Point
-- statement:
--   The T construction uses the exists lower Bound diagonal Exponents rational Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerBoundDiagonalExponentsRationalPointStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerBoundDiagonalExponentsRationalPointStatement.lean#L11-L12

import Mathlib
import Definitions.hex_32.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBoundDiagonalExponentsRationalPoint
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_83.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBoundDiagonalExponentsRationalPointStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lowerBound_diagonalExponents_rationalPoint : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∀ lv : GL (Fin j) (AF F ⊗[F] E) →* GAd σ J, IsLv σ J C D Z lv → ∀ W : Set (GAd σ J), IsCompact W → ∃ m₀ : ℕ, ∀ q ∈ fixG σ J C, ∀ l : Fin j → ℤ, ∀ w ∈ W, q * lv (tor F E l) * w ∈ ratPts σ J → ∀ i, -(m₀ : ℤ) ≤ l i := by sorry
