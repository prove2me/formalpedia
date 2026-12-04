-- Prove2me | Theorems.hex_0d.hex_03.Thm_GlobalTheory_CompanionTheory_AvgFree_Ord_exists_idems
-- name    : GlobalTheory.CompanionTheory.AvgFree.Ord.exists_idems
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:59:41.278583+00:00
-- url     : https://prove2.me/theorems/0d03ecc2-ec2b-5e75-9965-572fe811ba51
-- title:
--   Ord: exists idems
-- statement:
--   The Ord construction uses the exists idems property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L256-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L256-L385

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Ord
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.AvgFree.Ord.exists_idems (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ I : Finset (Fv F v ⊗[F] E), (∀ e ∈ I, e * e = e ∧ e ≠ 0) ∧
      (∀ e ∈ I, ∀ x y : Fv F v ⊗[F] E, (e * x) * (e * y) = 0 → e * x = 0 ∨ e * y = 0) ∧
      (∀ e ∈ I, ∀ x y : Fv F v ⊗[F] E, ∃ z ∈ (integralClosure (v.adicCompletionIntegers F) (Fv F v ⊗[F] E)).toSubring,
        e * x = z * (e * y) ∨ e * y = z * (e * x)) ∧
      (∀ x : Fv F v ⊗[F] E, (∀ e ∈ I, e * x = 0) → x = 0) := by sorry
