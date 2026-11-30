-- Prove2me | Theorems.hex_25.hex_8a.Thm_GlobalTheory_EmbHeight_htOf_le
-- name    : GlobalTheory.EmbHeight.htOf_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:17.93327+00:00
-- url     : https://prove2.me/theorems/258a505f-12ec-5ccd-9ac3-78a09c13be60
-- title:
--   Emb Height: ht Of le
-- statement:
--   The Emb Height construction uses the ht Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalEmbeddingLePow.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalEmbeddingLePow.lean#L32-L44

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem GlobalTheory.EmbHeight.htOf_le {R : Type} [CommRing R] {N₁ : Matrix m m R → ℝ≥0} {N : Matrix n n R → ℝ≥0}
    {f : Matrix m m R → Matrix n n R} {c : ℝ≥0} (hc : 1 ≤ c)
    (hN : ∀ (x : Matrix m m R) (h : ℝ≥0), 1 ≤ h → N₁ x ≤ h → N (f x) ≤ c * h)
    (X : GL n R) (x : GL m R) (h1 : (X : Matrix n n R) = f x)
    (h2 : ((X⁻¹ : GL n R) : Matrix n n R) = f (x⁻¹ : GL m R)) : htOf N X ≤ c * htOf N₁ x := by sorry
