-- Prove2me | Theorems.hex_00.hex_bf.Thm_GlobalTheory_CompanionTheory_SaGen_IsoSplit_exists_orthogonal_pair
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoSplit.exists_orthogonal_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:15:38.874138+00:00
-- url     : https://prove2.me/theorems/00bf6acf-37ed-5f38-8c71-46fc6f3dba2a
-- title:
--   Iso Split: exists orthogonal pair
-- statement:
--   The Iso Split construction uses the exists orthogonal pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicOfSplitIdempotent.lean#L38-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicOfSplitIdempotent.lean#L38-L56

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_65.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoSplit
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SaGen.IsoSplit.exists_orthogonal_pair [NumberField E] (σ : E →ₐ[F] E) (hσ : ∀ t, σ (σ t) = t) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (hM : 2 ≤ M) (hJ : IsHermND σ J) :
    ∃ x y : Fin M → E, hf σ J x x ≠ 0 ∧ hf σ J y y ≠ 0 ∧ hf σ J x y = 0 ∧ hf σ J y x = 0 := by sorry
