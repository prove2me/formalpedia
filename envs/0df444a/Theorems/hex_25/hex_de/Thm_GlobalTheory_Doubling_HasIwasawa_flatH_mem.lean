-- Prove2me | Theorems.hex_25.hex_de.Thm_GlobalTheory_Doubling_HasIwasawa_flatH_mem
-- name    : GlobalTheory.Doubling.HasIwasawa.flatH_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:03.843345+00:00
-- url     : https://prove2.me/theorems/25dedb07-9e9b-54cc-acbb-8b38ea8aa762
-- title:
--   Has Iwasawa: flat H mem
-- statement:
--   The Has Iwasawa construction uses the flat H mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L114-L118

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
variable {Q}
variable {σ ν K}
variable [TopologicalSpace R]
variable [IsTopologicalRing R] [FiniteDimensional F E]
variable [T2Space R]
variable (hν : Continuous ν) (hK : IsCompact (K : Set (HA R σ Q)))
include hν hK
open GlobalTheory.Doubling.HasIwasawa
variable (hI : HasIwasawa σ Q K)
include hI

theorem GlobalTheory.Doubling.HasIwasawa.flatH_mem {μ : (R ⊗[F] E)ˣ →* Circle} {s₀ : ℂ} {Φ : HA R σ Q → ℂ} (hΦ : Φ ∈ degPSH σ Q ν K μ s₀) (s : ℂ) :
    flatH σ Q ν K Φ s₀ s ∈ degPSH σ Q ν K μ s := by sorry
