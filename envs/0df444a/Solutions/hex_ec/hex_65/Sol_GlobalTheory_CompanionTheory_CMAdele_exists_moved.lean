-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMAdele.exists_moved
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:35:16.960372+00:00
-- url     : https://prove2.me/submissions/1028d793-bbbe-43a0-88d7-d22d9c7cc794

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : ∃ β : E, σ β ≠ β := by
  obtain ⟨-, hTC, -, hσ⟩ := h
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  by_contra hne
  push_neg at hne
  apply NumberField.InfinitePlace.isComplex_mk_iff.1 (hTC.isComplex (NumberField.InfinitePlace.mk τ))
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  have := hσ τ x
  rw [hne x] at this
  simpa [Complex.star_def] using this.symm
