-- Prove2me | Theorems.hex_20.hex_f6.Thm_GlobalTheory_EmbHeight_normFin_le
-- name    : GlobalTheory.EmbHeight.normFin_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:18.283174+00:00
-- url     : https://prove2.me/theorems/20f6e40b-5eb5-5fb1-ba72-984e70fbd894
-- title:
--   Emb Height: norm Fin le
-- statement:
--   The Emb Height construction uses the norm Fin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalEmbeddingLePow.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalEmbeddingLePow.lean#L73-L90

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
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
omit [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.EmbHeight.normFin_le (v : HeightOneSpectrum (𝓞 F)) (J : Matrix n m (Fv F v ⊗[F] E))
    (P : Matrix m n (Fv F v ⊗[F] E)) (K : Matrix n n (Fv F v ⊗[F] E))
    (x : Matrix m m (Fv F v ⊗[F] E)) (h : ℝ≥0) (h1 : 1 ≤ h) (hx : normFin F v x ≤ h) :
    normFin F v (J * x * P + K) ≤ max 1 (max (normFin F v J * normFin F v P) (normFin F v K)) * h := by sorry
