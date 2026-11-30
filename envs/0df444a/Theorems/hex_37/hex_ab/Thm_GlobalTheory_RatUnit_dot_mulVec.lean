-- Prove2me | Theorems.hex_37.hex_ab.Thm_GlobalTheory_RatUnit_dot_mulVec
-- name    : GlobalTheory.RatUnit.dot_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:25:57.48655+00:00
-- url     : https://prove2.me/theorems/37abc298-c9af-5e91-b949-6bdad8561041
-- title:
--   Rat Unit: dot mul Vec
-- statement:
--   The Rat Unit construction uses the dot mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvertibleUnitaryAdelicMatrixOfRationalUnitary.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvertibleUnitaryAdelicMatrixOfRationalUnitary.lean#L12-L18

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
open GlobalTheory GlobalTheory.RatUnit

theorem GlobalTheory.RatUnit.dot_mulVec {R : Type} [CommRing R] {r : ℕ} (σ : R →+* R) (G γ : Matrix (Fin r) (Fin r) R)
    (x y : Fin r → R) :
    (γ *ᵥ x) ⬝ᵥ (G *ᵥ (σ ∘ (γ *ᵥ y))) = x ⬝ᵥ ((γᵀ * G * γ.map σ) *ᵥ (σ ∘ y)) := by sorry
