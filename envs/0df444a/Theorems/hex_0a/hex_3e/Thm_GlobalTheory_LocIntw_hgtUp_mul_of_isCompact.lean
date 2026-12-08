-- Prove2me | Theorems.hex_0a.hex_3e.Thm_GlobalTheory_LocIntw_hgtUp_mul_of_isCompact
-- name    : GlobalTheory.LocIntw.hgtUp_mul_of_isCompact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:27:53.920339+00:00
-- url     : https://prove2.me/theorems/0a3ed192-351c-588a-87b8-5c477556ff82
-- title:
--   Loc Intw: hgt Up mul of is Compact
-- statement:
--   The Loc Intw construction uses the hgt Up mul of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L489-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L489-L491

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
variable [IsTopologicalRing R] [FiniteDimensional F E] [T2Space R]

theorem GlobalTheory.LocIntw.hgtUp_mul_of_isCompact (hν : Continuous ν) (hK : IsCompact (K : Set (HA R σ Q))) (p : upperParabolic R σ Q) {k : HA R σ Q}
    (hk : k ∈ K) : hgtUp R σ Q ν K (p * k) = ν (aUp R σ Q p) := by sorry
