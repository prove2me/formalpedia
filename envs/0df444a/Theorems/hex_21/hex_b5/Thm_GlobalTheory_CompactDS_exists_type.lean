-- Prove2me | Theorems.hex_21.hex_b5.Thm_GlobalTheory_CompactDS_exists_type
-- name    : GlobalTheory.CompactDS.exists_type
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:03.48079+00:00
-- url     : https://prove2.me/theorems/21b5bcf0-76f1-5b5b-8896-2682a9843b16
-- title:
--   Compact DS: exists type
-- statement:
--   The Compact DS construction uses the exists type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L25-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L25-L69

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.CompactDS.exists_type (T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E))
    (hadj : ∀ g x y, ⟪y, T g x⟫_ℂ = ⟪T gᴴ y, x⟫_ℂ) (Λ : Fin N → ℝ) (W : Submodule ℂ E)
    (hW : IsKStableOn (allPos N) T W)
    (hv : ∃ v ∈ W, v ≠ 0 ∧ IsWtOn (Formalism.REAL.Kset (allPos N)) T Λ v)
    (hd : ∀ μ, ∀ v ∈ W, v ≠ 0 → IsWtOn (Formalism.REAL.Kset (allPos N)) T μ v → CDom (allPos N) μ Λ) :
    ∃ S, IsKTypeOf (allPos N) T Λ S := by sorry
