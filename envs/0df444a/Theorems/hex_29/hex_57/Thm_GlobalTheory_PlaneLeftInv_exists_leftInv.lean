-- Prove2me | Theorems.hex_29.hex_57.Thm_GlobalTheory_PlaneLeftInv_exists_leftInv
-- name    : GlobalTheory.PlaneLeftInv.exists_leftInv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:33:19.781103+00:00
-- url     : https://prove2.me/theorems/29579f45-d08e-5fb9-a501-552f5546add3
-- title:
--   Plane Left Inv: exists left Inv
-- statement:
--   The Plane Left Inv construction uses the exists left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneLeftInverse.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneLeftInverse.lean#L36-L44

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_73.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.PlaneLeftInv

theorem GlobalTheory.PlaneLeftInv.exists_leftInv : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ r' s' i₀ i₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁), W.IsSkew σ B r' s' →
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ L : Matrix (Fin d₁) (Fin d) E, L * H'.ι = 1 := by sorry
