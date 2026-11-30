-- Prove2me | Theorems.hex_09.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_descent_core
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Descend.descent_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:41.02097+00:00
-- url     : https://prove2.me/theorems/090ae12c-6e6e-5922-82ac-a1cd5c6d6ba9
-- title:
--   Descend: descent core
-- statement:
--   The Descend construction uses the descent core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L131-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L131-L208

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC

theorem GlobalTheory.CompanionTheory.Ar.Flat.Descend.descent_core {K Ω C : Type} [Field K] [Field Ω] [Algebra K Ω] [Field C] [Algebra K C]
    [Nontrivial (Ω ⊗[K] C)] {ι : Type} (S : ι → Subring Ω) (hK : ∀ p k, algebraMap K Ω k ∈ S p)
    (e : ι → Ω) (he : ∀ p, e p ≠ 0) (τ υ : Ω ⊗[K] C) (hτυ : τ * υ = 1) (x y : ι → Ω ⊗[K] C)
    (hx : ∀ p, x p ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ a ∈ S p, ∃ c : C, z = a ⊗ₜ[K] c})
    (hy : ∀ p, y p ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ a ∈ S p, ∃ c : C, z = a ⊗ₜ[K] c})
    (hτ : ∀ p, τ = e p • x p) (hυ : ∀ p, e p • υ = y p)
    (H1 : ∀ a : Ω, a ≠ 0 → (∀ p, a ∈ S p) → ∃ k : K, a = algebraMap K Ω k)
    (H2 : ∀ t : Ω, t ≠ 0 → (∀ p, t / e p ∈ S p ∧ e p / t ∈ S p) → ∀ u : Ω, (∀ p, u / e p ∈ S p) →
      ∃ k : K, u = algebraMap K Ω k * t) :
    ∃ (t : Ω) (c : C), t ≠ 0 ∧ (∀ p, t / e p ∈ S p ∧ e p / t ∈ S p) ∧ τ = t ⊗ₜ[K] c := by sorry
