-- Prove2me | Theorems.hex_17.hex_88.Thm_GlobalTheory_LocIntw_intwLoc_nLoc_mul
-- name    : GlobalTheory.LocIntw.intwLoc_nLoc_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:43:19.711145+00:00
-- url     : https://prove2.me/theorems/17889af1-810e-5017-b76e-a5cda1487750
-- title:
--   Loc Intw: intw Loc n Loc mul
-- statement:
--   The Loc Intw construction uses the intw Loc n Loc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L479-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L479-L485

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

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

theorem GlobalTheory.LocIntw.intwLoc_nLoc_mul [IsTopologicalRing R] [FiniteDimensional F E] (hQ : Q = StdUnn.blk4 0 1 (-1) 0)
    (db : Measure (HermR R σ n)) [db.IsAddRightInvariant] (f : ℂ → HA R σ Q → ℂ) (s : ℂ) (b₀ : HermR R σ n)
    (g : HA R σ Q) : intwLoc R σ hQ db f s (nLoc R σ hQ b₀ * g) = intwLoc R σ hQ db f s g := by sorry
