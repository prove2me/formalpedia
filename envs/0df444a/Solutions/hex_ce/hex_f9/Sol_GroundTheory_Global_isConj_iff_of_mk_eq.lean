-- Prove2me | solution 1 for GroundTheory.Global.isConj_iff_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:36:24.285549+00:00
-- url     : https://prove2.me/submissions/940ead22-f819-414c-9ecd-c8a6ad48a8f5

import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem _root_.solution {φ ψ : L →+* ℂ} (h : mk φ = mk ψ) (σ : L ≃ₐ[K] L) :
    IsConj φ σ ↔ IsConj ψ σ  := by
  rcases (InfinitePlace.mk_eq_iff.mp h) with rfl | rfl
  · exact Iff.rfl
  · constructor
    · intro h1
      have key : ∀ x, starRingEnd ℂ (φ x) = φ (σ x) := fun x => RingHom.congr_fun h1 x
      ext x
      show starRingEnd ℂ (starRingEnd ℂ (φ x)) = starRingEnd ℂ (φ (σ x))
      rw [← key x]
    · intro h1
      have hh := ComplexEmbedding.isConj_apply_apply h1
      have key : ∀ x, starRingEnd ℂ (starRingEnd ℂ (φ x)) = starRingEnd ℂ (φ (σ x)) := fun x => RingHom.congr_fun h1 x
      ext x
      have h2 := key (σ x)
      rw [hh x] at h2
      show starRingEnd ℂ (φ x) = φ (σ x)
      simp at h2
      rw [h2]

